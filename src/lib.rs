//! Reports which functions can panic, why, and through what call path.
//!
//! The analysis proper is the taxonomy, the graph, the solver and the witness
//! search. None of it depends on the compiler: the driver produces
//! [`Artifact`] values and everything here works from those, which is what
//! lets the whole thing be tested without building a crate first.
//!
//! The binaries are thin shells around these modules, so argument parsing and
//! rendering can be exercised directly by tests.

pub mod category;
pub mod eliminated;
pub mod graph;
pub mod ir;
pub mod model;
pub mod sinks;
pub mod solve;
pub mod util;
pub mod verify;
pub mod witness;

/// Shared by the interactive view and the drawing, so it is only built
/// when one of them is.
#[cfg(any(feature = "serve", feature = "svg"))]
pub mod api;
pub mod args;
pub mod check;
/// The colours the view and the drawing share, so it is built with either.
#[cfg(any(feature = "serve", feature = "svg"))]
pub mod palette;
pub mod report;
pub mod run;
pub mod select;
#[cfg(feature = "serve")]
pub mod serve;
#[cfg(feature = "svg")]
pub mod svg;

pub use crate::{
    category::{Category, CategorySet, Termination, parse_selector},
    graph::{FuncId, Graph},
    model::{
        Artifact, Backend, Body, BuildConfig, CallSite, Detail, EdgeKind,
        FuncKey, Guard, Loc, OPEN_PREFIX, PanicSite, Reified, StdMode,
        UnwindOrigin,
    },
    solve::{Policy, Solution, Solver},
    witness::{Terminal, Witness},
};
