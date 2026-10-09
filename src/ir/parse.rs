//! A line oriented reader for the textual form of LLVM IR.
//!
//! The reader keeps what the analysis needs and passes over the rest. A
//! line it does not recognise is skipped, and a call whose callee it cannot
//! make out is kept as an unknown callee rather than dropped, so a form the
//! reader has not met makes a function look less certain instead of more.

use super::{
    module::{
        Attrs, Block, Call, Callee, End, Exit, Function, Inst, Module, Pad,
    },
    text::{has_word, matching, name_token, number_after},
};

/// Reads a module.
#[must_use]
pub fn parse(source: &str) -> Module<'_> {
    let mut reader = Reader { source, at: 0 };
    let mut module = Module::default();
    while let Some(line) = reader.line() {
        if line.starts_with("define ") {
            let parsed = function(&mut reader, line);
            module.functions.extend(parsed);
        } else if line.starts_with('@') {
            global(&mut module, line);
        } else if line.starts_with("attributes #") {
            group(&mut module, line);
        } else if line.starts_with('!') {
            module.debug.add_line(line);
        }
    }
    module
}

struct Reader<'a> {
    source: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    /// The next line, and the position it starts at.
    fn line(&mut self) -> Option<&'a str> {
        self.line_at().map(|(_, line)| line)
    }

    fn line_at(&mut self) -> Option<(usize, &'a str)> {
        let rest = self.source.get(self.at..)?;
        if rest.is_empty() {
            return None;
        }
        let start = self.at;
        let len = rest.find('\n').unwrap_or(rest.len());
        self.at = start + len + 1;
        let line = rest.get(..len)?;
        Some((start, line.strip_suffix('\r').unwrap_or(line)))
    }

    /// The text from `start` to the end of the line that ends at `end`.
    fn span(&self, start: usize, end: usize) -> &'a str {
        self.source.get(start..end).unwrap_or_default()
    }
}

/// Reads a global variable or an alias.
fn global<'a>(module: &mut Module<'a>, line: &'a str) {
    let Some((name, rest)) = name_token(line) else {
        return;
    };
    let Some(rest) = rest.trim_start().strip_prefix('=') else {
        return;
    };
    let rest = rest.trim();
    for word in rest.split_whitespace().take(8) {
        match word {
            "alias" | "ifunc" => {
                let target = rest
                    .rfind('@')
                    .and_then(|at| rest.get(at..))
                    .and_then(name_token);
                if let Some((target, _)) = target {
                    module.aliases.insert(name, target);
                }
                return;
            }
            "constant" | "global" => break,
            _ => {}
        }
    }
    module.globals.insert(name, rest);
}

/// Reads an attribute group.
fn group(module: &mut Module<'_>, line: &str) {
    let Some(id) = number_after(line, "#") else {
        return;
    };
    let (Some(open), Some(close)) = (line.find('{'), line.rfind('}')) else {
        return;
    };
    let body = line.get(open + 1..close).unwrap_or_default();
    let nounwind = body
        .split_whitespace()
        .filter(|word| !word.starts_with('"'))
        .any(|word| word == "nounwind");
    module.groups.insert(id, Attrs { nounwind });
}

/// Reads a function definition, and the whole of its body.
fn function<'a>(
    reader: &mut Reader<'a>,
    header: &'a str,
) -> Option<Function<'a>> {
    let named = header.find('@').and_then(|at| header.get(at..));
    let parsed = named.and_then(name_token).and_then(|(name, rest)| {
        let close = matching(rest, rest.find('(')?)?;
        let tail = rest.get(close + 1..)?;
        Some((name, number_after(tail, "#"), number_after(tail, "!dbg !")))
    });
    let mut body = Body::default();
    while let Some((start, line)) = reader.line_at() {
        if line.starts_with('}') {
            break;
        }
        body.line(reader, start, line);
    }
    let (name, group, dbg) = parsed?;
    let (blocks, vtable) = body.finish(reader);
    Some(Function {
        name,
        group,
        dbg,
        blocks,
        vtable,
    })
}

/// The blocks of a function being read.
#[derive(Default)]
struct Body<'a> {
    blocks: Vec<Block<'a>>,
    current: Block<'a>,
    named: bool,
    vtable: Vec<&'a str>,
    /// Where the instruction in progress starts and ends. An instruction
    /// continues over the lines that are indented further than it is.
    pending: Option<(usize, usize)>,
}

impl<'a> Body<'a> {
    fn line(&mut self, reader: &Reader<'a>, start: usize, line: &'a str) {
        let trimmed = line.trim_start();
        // Debug records are printed in place of the intrinsic calls that
        // used to carry the same facts, and say nothing about control flow.
        if trimmed.is_empty()
            || trimmed.starts_with(';')
            || trimmed.starts_with("#dbg_")
        {
            return;
        }
        let indent = line.len() - trimmed.len();
        if indent == 0 {
            self.flush(reader);
            self.label(line);
        } else if indent == 2 && !trimmed.starts_with(']') {
            self.flush(reader);
            self.pending = Some((start, start + line.len()));
        } else if let Some((from, _)) = self.pending {
            self.pending = Some((from, start + line.len()));
        }
    }

    fn label(&mut self, line: &'a str) {
        let name = line.strip_prefix('"').map_or_else(
            || line.split(':').next(),
            |quoted| quoted.split('"').next(),
        );
        let next = Block {
            label: name.unwrap_or_default(),
            ..Block::default()
        };
        let done = std::mem::replace(&mut self.current, next);
        // The first block may have no label line, and so exists before the
        // first label does. It is dropped again when nothing was in it.
        if self.named || !done.insts.is_empty() || !done.exits.is_empty() {
            self.blocks.push(done);
        }
        self.named = true;
    }

    fn flush(&mut self, reader: &Reader<'a>) {
        let Some((start, end)) = self.pending.take() else {
            return;
        };
        self.instruction(reader.span(start, end));
    }

    fn finish(mut self, reader: &Reader<'a>) -> (Vec<Block<'a>>, Vec<&'a str>) {
        self.flush(reader);
        self.blocks.push(self.current);
        (self.blocks, self.vtable)
    }

    fn instruction(&mut self, text: &'a str) {
        let text = text.trim_start();
        let (result, body) = match text.strip_prefix('%') {
            Some(_) => text
                .split_once(" = ")
                .map_or((None, text), |(name, rest)| (Some(name), rest)),
            None => (None, text),
        };
        let (op, rest) = split_word(body);
        let (op, rest) = if matches!(op, "tail" | "musttail" | "notail") {
            split_word(rest)
        } else {
            (op, rest)
        };
        match op {
            "call" | "callbr" => self.call(rest, false),
            "invoke" => {
                self.call(rest, true);
                self.exits(rest);
            }
            "br" | "switch" | "indirectbr" | "catchret" | "cleanupret"
            | "catchswitch" => self.exits(rest),
            "ret" => self.current.end = End::Return,
            "unreachable" => self.current.end = End::Unreachable,
            "resume" => self.current.end = End::Resume,
            "landingpad" => self.current.insts.push(Inst::Pad(Pad {
                cleanup: has_word(rest, "cleanup"),
                catches: has_word(rest, "catch"),
                filters: has_word(rest, "filter"),
            })),
            "load" => {
                if let Some(name) = result
                    && rest.contains("!invariant.load")
                {
                    self.vtable.push(name.strip_prefix('%').unwrap_or(name));
                }
            }
            _ => {}
        }
    }

    fn call(&mut self, rest: &'a str, invoke: bool) {
        let (callee, args, tail) = callee(rest, &self.vtable);
        self.current.insts.push(Inst::Call(Call {
            callee,
            args,
            group: number_after(tail, "#"),
            dbg: number_after(tail, "!dbg !"),
            invoke,
        }));
    }

    fn exits(&mut self, text: &'a str) {
        let mut rest = text;
        while let Some(at) = rest.find("label %") {
            let before = rest.get(..at).unwrap_or_default();
            let unwind = before.trim_end().ends_with("unwind");
            let Some(token) = rest.get(at + 6..) else {
                break;
            };
            let Some((to, after)) = name_token(token) else {
                break;
            };
            self.current.exits.push(Exit { to, unwind });
            rest = after;
        }
    }
}

/// The first word of some text and what follows it.
fn split_word(text: &str) -> (&str, &str) {
    let text = text.trim_start();
    text.split_once(char::is_whitespace).unwrap_or((text, ""))
}

/// Finds what a call calls, its arguments, and the text after them.
fn callee<'a>(
    after: &'a str,
    vtable: &[&str],
) -> (Callee<'a>, &'a str, &'a str) {
    let head_end = after.find(['@', '%']).unwrap_or(after.len());
    let head = after.get(..head_end).unwrap_or_default();
    let flags = head.split('"').next().unwrap_or_default();
    if has_word(flags, "asm") {
        let unwinds = has_word(flags, "unwind");
        return (Callee::Asm { unwinds }, "", after);
    }
    let mut from = head_end;
    // A return type can be a named type, which also starts with a sigil.
    // The callee is the first name that is followed by an argument list.
    for _ in 0..8 {
        let Some(token) = after.get(from..) else {
            break;
        };
        let Some((name, rest)) = name_token(token) else {
            break;
        };
        if rest.starts_with('(') {
            let Some(close) = matching(rest, 0) else {
                break;
            };
            let args = rest.get(1..close).unwrap_or_default();
            let tail = rest.get(close + 1..).unwrap_or_default();
            let callee = if token.starts_with('@') {
                Callee::Direct(name)
            } else {
                Callee::Indirect {
                    vtable: vtable.contains(&name),
                }
            };
            return (callee, args, tail);
        }
        let used = from + token.len() - rest.len();
        match after.get(used..).and_then(|more| more.find(['@', '%'])) {
            Some(next) => from = used + next,
            None => break,
        }
    }
    (Callee::Unknown, "", after)
}
