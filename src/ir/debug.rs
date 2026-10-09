//! The debug metadata of a module.
//!
//! Only what attributes an instruction to the source function it was
//! written in is read: locations, the scopes they sit in, the functions
//! those scopes belong to, and the files. A location names the place an
//! instruction was written and the place its function was inlined into,
//! which chains until the function the instruction now lives in. That chain
//! is what lets a panic that survived the optimizer be traced back through
//! the functions that were inlined around it.

use super::text::{TopLevel, last_number_after};
use crate::util::Map;

/// The most scopes a chain of inlined calls or nested blocks is followed
/// through. Real code inlines a few dozen deep at most.
const MAX_DEPTH: usize = 256;

/// A function the source defines, as its debug metadata describes it.
#[derive(Debug, Clone, Copy)]
pub struct Subprogram<'a> {
    /// The name as written, with its generic arguments.
    pub name: &'a str,
    /// The symbol the function is compiled under, when it has one.
    pub linkage: Option<&'a str>,
    /// The metadata id of the file it is written in.
    pub file: Option<u32>,
    /// The line it starts on.
    pub line: u32,
}

#[derive(Debug, Clone, Copy)]
struct Location {
    line: u32,
    col: u32,
    scope: u32,
    inlined_at: Option<u32>,
}

#[derive(Debug, Clone, Copy)]
enum Node<'a> {
    Location(Location),
    Subprogram(Subprogram<'a>),
    /// A lexical block, or a switch of file inside one.
    Scope {
        parent: u32,
        file: Option<u32>,
    },
    File(&'a str),
}

/// One step of the chain of calls an instruction was inlined through.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Frame {
    /// The metadata id of the function the position is in.
    pub subprogram: u32,
    /// The metadata id of the file the position is in.
    pub file: Option<u32>,
    /// The line.
    pub line: u32,
    /// The column, zero when the compiler did not record one.
    pub col: u32,
}

/// The debug metadata read out of a module.
#[derive(Debug, Default)]
pub struct DebugInfo<'a> {
    nodes: Map<u32, Node<'a>>,
}

impl<'a> DebugInfo<'a> {
    /// Reads one line of the module, keeping it when it is a node this
    /// reader uses.
    pub fn add_line(&mut self, line: &'a str) {
        let Some(rest) = line.strip_prefix('!') else {
            return;
        };
        let Some((id, node)) = rest.split_once(" = ") else {
            return;
        };
        let Ok(id) = id.parse::<u32>() else {
            return;
        };
        let node = node.strip_prefix("distinct ").unwrap_or(node);
        let Some(node) = node.strip_prefix("!DI") else {
            return;
        };
        let Some((kind, body)) = node.split_once('(') else {
            return;
        };
        let body = body.rsplit_once(')').map_or(body, |(inner, _)| inner);
        if let Some(parsed) = Self::node(kind, body) {
            self.nodes.insert(id, parsed);
        }
    }

    fn node(kind: &str, body: &'a str) -> Option<Node<'a>> {
        match kind {
            "Location" => Some(Node::Location(Location {
                line: field_number(body, "line").unwrap_or(0),
                col: field_number(body, "column").unwrap_or(0),
                scope: field_ref(body, "scope")?,
                inlined_at: field_ref(body, "inlinedAt"),
            })),
            "Subprogram" => Some(Node::Subprogram(Subprogram {
                name: field_text(body, "name").unwrap_or_default(),
                linkage: field_text(body, "linkageName"),
                file: field_ref(body, "file"),
                line: field_number(body, "line").unwrap_or(0),
            })),
            "LexicalBlock" | "LexicalBlockFile" => Some(Node::Scope {
                parent: field_ref(body, "scope")?,
                file: field_ref(body, "file"),
            }),
            "File" => Some(Node::File(field_text(body, "filename")?)),
            _ => None,
        }
    }

    /// The chain of positions a location stands for, innermost first.
    ///
    /// The first frame is where the instruction was written, in the
    /// function it was written in. Each later frame is where the previous
    /// function was inlined, in the function that contains it, and the last
    /// is a position in the function the instruction now lives in. The
    /// chain is empty when the location is unknown.
    pub fn frames(&self, location: u32, out: &mut Vec<Frame>) {
        out.clear();
        let mut at = Some(location);
        for _ in 0..MAX_DEPTH {
            let Some(id) = at else { break };
            let Some(Node::Location(here)) = self.nodes.get(&id) else {
                break;
            };
            let Some((subprogram, file)) = self.owner(here.scope) else {
                break;
            };
            out.push(Frame {
                subprogram,
                file,
                line: here.line,
                col: here.col,
            });
            at = here.inlined_at;
        }
    }

    /// The function a scope belongs to, and the file it names on the way.
    fn owner(&self, scope: u32) -> Option<(u32, Option<u32>)> {
        let mut at = scope;
        let mut file = None;
        for _ in 0..MAX_DEPTH {
            match self.nodes.get(&at)? {
                Node::Subprogram(sub) => {
                    return Some((at, file.or(sub.file)));
                }
                Node::Scope { parent, file: own } => {
                    file = file.or(*own);
                    at = *parent;
                }
                Node::Location(_) | Node::File(_) => return None,
            }
        }
        None
    }

    /// The function a metadata id names.
    #[must_use]
    pub fn subprogram(&self, id: u32) -> Option<&Subprogram<'a>> {
        match self.nodes.get(&id)? {
            Node::Subprogram(sub) => Some(sub),
            _ => None,
        }
    }

    /// The path a file id names, as the compiler recorded it.
    #[must_use]
    pub fn file_name(&self, id: u32) -> Option<&'a str> {
        match self.nodes.get(&id)? {
            Node::File(name) => Some(name),
            _ => None,
        }
    }
}

/// The value of a `key: value` field.
fn field<'a>(body: &'a str, key: &str) -> Option<&'a str> {
    TopLevel::new(body).find_map(|item| {
        let (name, value) = item.split_once(':')?;
        (name.trim() == key).then(|| value.trim())
    })
}

fn field_number(body: &str, key: &str) -> Option<u32> {
    field(body, key)?.parse().ok()
}

fn field_ref(body: &str, key: &str) -> Option<u32> {
    last_number_after(field(body, key)?, "!")
}

/// A quoted field with its quotes removed and its escapes left alone.
fn field_text<'a>(body: &'a str, key: &str) -> Option<&'a str> {
    field(body, key)?.strip_prefix('"')?.strip_suffix('"')
}
