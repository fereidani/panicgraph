//! What the analysis keeps of a module.
//!
//! A module is far larger than the part of it that matters. Instructions
//! that neither call nor change where control goes are not kept at all, so a
//! parsed function is a graph of blocks holding only its calls, its landing
//! pads, and the edges between blocks.

use super::{debug::DebugInfo, text};
use crate::util::Map;

/// The function attributes that decide what a call can do.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Attrs {
    /// The function cannot unwind.
    pub nounwind: bool,
}

/// What a call instruction calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Callee<'a> {
    /// A function named in the instruction.
    Direct(&'a str),
    /// A function reached through a value.
    Indirect {
        /// Whether the value was loaded out of a vtable.
        vtable: bool,
    },
    /// Inline assembly.
    Asm {
        /// Whether the assembly is allowed to unwind.
        unwinds: bool,
    },
    /// A callee the reader could not make out.
    Unknown,
}

/// A call or an invoke.
#[derive(Debug, Clone)]
pub struct Call<'a> {
    /// What is called.
    pub callee: Callee<'a>,
    /// The text between the parentheses of the argument list.
    pub args: &'a str,
    /// The number of the attribute group on the call, when it has one.
    pub group: Option<u32>,
    /// The metadata id of the location the instruction was written at.
    pub dbg: Option<u32>,
    /// Whether the call has a landing pad to unwind to.
    pub invoke: bool,
}

/// A landing pad and the clauses it was given.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Pad {
    /// It runs cleanup code and carries on unwinding.
    pub cleanup: bool,
    /// It catches the exception.
    pub catches: bool,
    /// It filters exceptions, which is how a terminating pad is spelled.
    pub filters: bool,
}

/// An instruction the analysis keeps.
#[derive(Debug, Clone)]
pub enum Inst<'a> {
    /// A call, or an invoke.
    Call(Call<'a>),
    /// A landing pad.
    Pad(Pad),
}

/// How control leaves a block when it does not branch.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum End {
    /// To the blocks it names, or nowhere for a block that cannot be left.
    #[default]
    Jump,
    /// Back to the caller.
    Return,
    /// Into code that can never run.
    Unreachable,
    /// On with an unwind that is already in flight.
    Resume,
}

/// A place control can go from a block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Exit<'a> {
    /// The label of the block it goes to.
    pub to: &'a str,
    /// Whether it is the edge taken when a call unwinds.
    pub unwind: bool,
}

/// A basic block.
#[derive(Debug, Clone, Default)]
pub struct Block<'a> {
    /// The label, empty for a first block that was left unnamed.
    pub label: &'a str,
    /// The calls and landing pads, in order.
    pub insts: Vec<Inst<'a>>,
    /// The places the block can go.
    pub exits: Vec<Exit<'a>>,
    /// How the block ends when it goes nowhere.
    pub end: End,
}

/// A function the module defines.
#[derive(Debug, Clone)]
pub struct Function<'a> {
    /// The symbol.
    pub name: &'a str,
    /// The number of its attribute group.
    pub group: Option<u32>,
    /// The metadata id of its debug description.
    pub dbg: Option<u32>,
    /// The blocks, entry first.
    pub blocks: Vec<Block<'a>>,
    /// The local values loaded out of a vtable.
    pub vtable: Vec<&'a str>,
}

/// A parsed module.
#[derive(Debug, Default)]
pub struct Module<'a> {
    /// The functions the module defines.
    pub functions: Vec<Function<'a>>,
    /// Alias names and the names they stand for.
    pub aliases: Map<&'a str, &'a str>,
    /// The attributes of each attribute group.
    pub groups: Map<u32, Attrs>,
    /// Every global, by name, with the text that follows its `=`.
    pub globals: Map<&'a str, &'a str>,
    /// The debug metadata.
    pub debug: DebugInfo<'a>,
}

impl<'a> Module<'a> {
    /// The attributes of an attribute group.
    #[must_use]
    pub fn attrs(&self, group: Option<u32>) -> Attrs {
        group
            .and_then(|id| self.groups.get(&id))
            .copied()
            .unwrap_or_default()
    }

    /// The name a symbol finally stands for once aliases are followed.
    #[must_use]
    pub fn resolve(&self, name: &'a str) -> &'a str {
        let mut at = name;
        // Alias chains are short; the bound only keeps a cycle in a damaged
        // module from running forever.
        for _ in 0..16 {
            match self.aliases.get(at) {
                Some(next) => at = next,
                None => break,
            }
        }
        at
    }

    /// The bytes of a constant string global.
    #[must_use]
    pub fn string_of(&self, global: &str) -> Option<Vec<u8>> {
        let init = self.globals.get(global)?;
        let escaped = text::c_string(init)?;
        let mut bytes = Vec::with_capacity(escaped.len());
        text::decode_bytes(escaped, &mut bytes);
        Some(bytes)
    }
}
