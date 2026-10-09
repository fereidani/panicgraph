//! The constants a call into a panic entry point is handed.
//!
//! A panic entry point takes the place it was called from, as a pointer to a
//! constant, and often a message. Both are globals in the module, so they
//! can be read back out even when the call was inlined and no debug
//! information says where it came from.

use super::{
    module::Module,
    text::{TopLevel, c_string, decode_bytes, name_token, trailing_integer},
};
use crate::Loc;

/// The longest message kept, in characters.
const MAX_MESSAGE: usize = 72;

/// The arguments of one call.
pub struct Arguments<'m, 'a> {
    module: &'m Module<'a>,
    items: Vec<&'a str>,
}

impl<'m, 'a> Arguments<'m, 'a> {
    /// Splits the text between the parentheses of a call.
    #[must_use]
    pub fn new(module: &'m Module<'a>, args: &'a str) -> Self {
        Self {
            module,
            items: TopLevel::new(args).collect(),
        }
    }

    /// The place a panic is reported at, when it is passed as a constant.
    ///
    /// The place is the last argument of every entry point that has one.
    #[must_use]
    pub fn location(&self) -> Option<Loc> {
        let global = global_in(self.items.last()?)?;
        self.place(global)
    }

    fn place(&self, global: &str) -> Option<Loc> {
        let init = self.module.globals.get(global)?;
        let literal = init.get(init.find("<{ ptr @")?..)?;
        let (file, rest) = name_token(literal.get(literal.find('@')?..)?)?;
        let mut bytes = Vec::with_capacity(16);
        decode_bytes(c_string(rest)?, &mut bytes);
        let length = u64::from_le_bytes(word(&bytes, 0)?);
        let line = u32::from_le_bytes(word(&bytes, 8)?);
        let col = u32::from_le_bytes(word(&bytes, 12)?);
        let name = self.module.string_of(file)?;
        let name = name.get(..usize::try_from(length).ok()?.min(name.len()))?;
        Some(Loc {
            file: String::from_utf8(name.to_vec()).ok()?,
            line,
            col,
        })
    }

    /// The text of the message, when the call passes a plain string.
    ///
    /// A bare panic, an unwrap, and an expect pass the message and its
    /// length. A formatted panic whose arguments were all folded passes a
    /// template and a tagged length instead, and reads the same once the
    /// tag is taken off. Anything that does not decode to plain text is
    /// left alone: a template with holes in it is not a message.
    #[must_use]
    pub fn message(&self) -> Option<String> {
        let global = global_in(self.items.first()?)?;
        let length = length_of(self.items.get(1)?)?;
        let bytes = self.module.string_of(global)?;
        let text = std::str::from_utf8(bytes.get(..length)?).ok()?;
        if text.is_empty()
            || text.chars().any(|c| c.is_control() && !"\n\t".contains(c))
        {
            return None;
        }
        let mut out: String = text.chars().take(MAX_MESSAGE).collect();
        if out.len() < text.len() {
            out.push_str("...");
        }
        Some(out)
    }

    /// The symbols a global argument's initializer refers to.
    ///
    /// A trait object is a pointer and a table, and the table names the
    /// functions of the type behind it. That is how the type of a value
    /// passed as `&dyn Debug` can be told without any debug information.
    #[must_use]
    pub fn symbols_in(&self, index: usize) -> Vec<&'a str> {
        let Some(global) = self.items.get(index).copied().and_then(global_in)
        else {
            return Vec::new();
        };
        let Some(init) = self.module.globals.get(global) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let mut rest: &str = init;
        while let Some(at) = rest.find('@') {
            let Some((name, after)) = rest.get(at..).and_then(name_token)
            else {
                break;
            };
            out.push(name);
            rest = after;
        }
        out
    }

    /// The arguments as written.
    #[must_use]
    pub fn items(&self) -> &[&'a str] {
        &self.items
    }
}

/// The name of the first global an argument mentions.
#[must_use]
pub fn global_in(argument: &str) -> Option<&str> {
    let at = argument.find('@')?;
    name_token(argument.get(at..)?).map(|(name, _)| name)
}

/// A little endian word out of a decoded constant.
fn word<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    <[u8; N]>::try_from(bytes.get(at..at + N)?).ok()
}

/// The length an argument gives a string, as a plain integer or as the
/// tagged pointer a folded format string uses.
fn length_of(argument: &str) -> Option<usize> {
    const TAGGED: &str = "inttoptr (i64 ";
    if let Some(at) = argument.find(TAGGED) {
        let tail = argument.get(at + TAGGED.len()..)?;
        let digits = tail.split_whitespace().next()?;
        let tagged: u64 = digits.parse().ok()?;
        return (tagged & 1 == 1)
            .then(|| usize::try_from(tagged >> 1).ok())
            .flatten();
    }
    usize::try_from(trailing_integer(argument)?).ok()
}
