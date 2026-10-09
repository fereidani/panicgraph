//! Reads which functions can panic out of LLVM IR.
//!
//! The IR a compiler emits is what the optimizer left, so a check it proved
//! cannot fail is not in it. Reading that instead of MIR answers a different
//! question than the MIR reader does: not what the source says could panic,
//! but what the build still does. Nothing here depends on the compiler, only
//! on the text of the IR, so the whole reader works from strings and is
//! tested without building a crate.
//!
//! The text is parsed into a small model of blocks, calls and landing pads
//! ([`module`]), the debug metadata is read so a call can be traced back
//! through the functions it was inlined through ([`debug`]), and the
//! extractor turns that into the same bodies the MIR reader produces
//! ([`extract`]), which is why every report, check and drawing works on
//! either.

mod acc;
mod cfg;
mod classify;
mod consts;
pub mod debug;
mod events;
pub mod extract;
pub mod module;
pub mod names;
mod parse;
pub mod text;

pub use crate::ir::{
    extract::{Extractor, Options, extract},
    parse::parse,
};
