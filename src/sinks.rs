//! Panic entry points known by their readable path.
//!
//! A compiled artifact has no def ids, only symbols, so the entry points the
//! analysis recognises are named by the path a symbol demangles to. The table
//! lives here once and both readers of compiled code use it: the sweep of
//! machine code and the reader of LLVM IR.
//!
//! Paths are matched as substrings, most specific first, because the same
//! entry point is spelled differently across toolchains: a constant panic has
//! lived directly under `core::panicking` and under a module of its own.

use crate::category::{Category, Termination};

/// What reaching one panic entry point raises.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sink {
    /// Every panic the entry point can raise. Most raise exactly one; a
    /// funnel raises one of several, decided at run time, and all of them
    /// are listed so that assuming one impossible cannot clear another.
    pub raises: &'static [(Category, Termination)],
    /// The compiler's own wording, for the checks it inserts itself.
    pub reason: Option<&'static str>,
    /// Whether the entry point is the failure path of an unwrap, whose
    /// category depends on the error that was discarded.
    pub unwrap_like: bool,
}

impl Sink {
    /// The category of the first panic the entry point raises.
    #[must_use]
    pub fn category(&self) -> Option<Category> {
        self.raises.first().map(|(category, _)| *category)
    }
}

use Category::{
    AllocFailure, Borrow, CapacityOverflow, DivideByZero, Explicit, Fmt, Index,
    MisalignedRef, NullDeref, Overflow, Poison, RefCountOverflow,
    RemainderByZero, StrBoundary, UbCheck, Unwrap,
};
use Termination::{Abort, Unwind};

const fn one(
    raises: &'static [(Category, Termination)],
    reason: Option<&'static str>,
) -> Sink {
    Sink {
        raises,
        reason,
        unwrap_like: false,
    }
}

const UNWRAPS: Sink = Sink {
    raises: &[(Unwrap, Unwind), (Poison, Unwind), (Fmt, Unwind)],
    reason: None,
    unwrap_like: true,
};

const RAISED_OR_ALLOC: Sink =
    one(&[(CapacityOverflow, Unwind), (AllocFailure, Abort)], None);

const COROUTINE: Option<&str> = Some("coroutine resumed after completion");

/// Entry points by the path they demangle to, most specific first.
const TABLE: &[(&str, Sink)] = &[
    (
        "core::panicking::panic_bounds_check",
        one(&[(Index, Unwind)], Some("index out of bounds")),
    ),
    ("core::slice::index::slice_", one(&[(Index, Unwind)], None)),
    (
        "core::slice::index::RangeError",
        one(&[(Index, Unwind)], None),
    ),
    (
        "core::str::slice_error_fail",
        one(&[(StrBoundary, Unwind)], None),
    ),
    ("core::option::unwrap_failed", UNWRAPS),
    ("core::option::expect_failed", UNWRAPS),
    ("core::result::unwrap_failed", UNWRAPS),
    ("core::cell::panic_already", one(&[(Borrow, Unwind)], None)),
    (
        "alloc::raw_vec::capacity_overflow",
        one(&[(CapacityOverflow, Unwind)], None),
    ),
    ("alloc::raw_vec::handle_error", RAISED_OR_ALLOC),
    ("alloc::raw_vec::handle_reserve", RAISED_OR_ALLOC),
    ("handle_alloc_error", one(&[(AllocFailure, Abort)], None)),
    (
        "panic_const_div_by_zero",
        one(&[(DivideByZero, Unwind)], Some("attempt to divide by zero")),
    ),
    (
        "panic_const_rem_by_zero",
        one(
            &[(RemainderByZero, Unwind)],
            Some("attempt to take remainder by zero"),
        ),
    ),
    (
        "panic_const_coroutine",
        one(&[(Explicit, Unwind)], COROUTINE),
    ),
    ("panic_const_async", one(&[(Explicit, Unwind)], COROUTINE)),
    ("panic_const_gen_fn", one(&[(Explicit, Unwind)], COROUTINE)),
    (
        "panic_const_neg_overflow",
        one(&[(Overflow, Unwind)], Some("negation overflow")),
    ),
    (
        "panic_const_",
        one(&[(Overflow, Unwind)], Some("arithmetic overflow")),
    ),
    (
        "panic_misaligned_pointer",
        one(
            &[(MisalignedRef, Abort)],
            Some("misaligned pointer dereference"),
        ),
    ),
    (
        "panic_null_pointer",
        one(&[(NullDeref, Abort)], Some("null pointer dereference")),
    ),
    (
        "core::panicking::panic_nounwind",
        one(&[(Explicit, Abort)], None),
    ),
    (
        "core::panicking::panic_cannot_unwind",
        one(&[(Explicit, Abort)], None),
    ),
    (
        "core::panicking::panic_in_cleanup",
        one(&[(Explicit, Abort)], None),
    ),
    // Raising a caught payload again is a panic in its own right.
    ("resume_unwind", one(&[(Explicit, Unwind)], None)),
    ("len_mismatch_fail", one(&[(Explicit, Unwind)], None)),
    (
        "std::panicking::begin_panic",
        one(&[(Explicit, Unwind)], None),
    ),
    ("std::rt::begin_panic", one(&[(Explicit, Unwind)], None)),
    (
        "std::panicking::rust_panic_without_hook",
        one(&[(Explicit, Unwind)], None),
    ),
    // Anything else inside the panic machinery still raises a panic.
    ("core::panicking::", one(&[(Explicit, Unwind)], None)),
];

/// Looks a demangled path up in the table.
#[must_use]
pub fn lookup(demangled: &str) -> Option<&'static Sink> {
    TABLE
        .iter()
        .find(|(pattern, _)| demangled.contains(pattern))
        .map(|(_, sink)| sink)
}

/// Functions that raise one kind of panic, by the last segment of their
/// path.
///
/// Third party collections carry their own allocation failure funnels, for
/// example hashbrown's `Fallibility::capacity_overflow`. Suppressing
/// allocation panics has to reach those too, otherwise every crate using a
/// hash map keeps reporting allocation noise.
const FUNNELS: &[(&str, Sink)] = &[
    (
        "capacity_overflow",
        one(&[(CapacityOverflow, Unwind)], None),
    ),
    ("handle_alloc_error", one(&[(AllocFailure, Abort)], None)),
    ("alloc_err", one(&[(AllocFailure, Abort)], None)),
    ("oom", one(&[(AllocFailure, Abort)], None)),
    (
        "__rust_alloc_error_handler",
        one(&[(AllocFailure, Abort)], None),
    ),
    ("__rg_oom", one(&[(AllocFailure, Abort)], None)),
    ("__rdl_oom", one(&[(AllocFailure, Abort)], None)),
    (
        "panic_arc_overflow",
        one(&[(RefCountOverflow, Unwind)], None),
    ),
    (
        "panic_rc_overflow",
        one(&[(RefCountOverflow, Unwind)], None),
    ),
    // Generated by the standard library's `ub_checks` macro.
    ("precondition_check", one(&[(UbCheck, Abort)], None)),
];

/// The crates the standard library is built from.
const LIBRARY: &[&str] = &["core", "alloc", "std"];

/// The funnel a function is, going by the last segment of its path.
///
/// Names count in the standard library and in dependencies. A local function
/// named `oom` may index or unwrap, and filing those panics under a category
/// suppressed by default would hide them. Only the standard library's macro
/// generates `precondition_check`.
#[must_use]
pub fn funnel(leaf: &str, krate: &str, local: bool) -> Option<&'static Sink> {
    let (_, sink) = FUNNELS.iter().find(|(name, _)| *name == leaf)?;
    let library = LIBRARY.contains(&krate);
    let only_ub = sink.raises.iter().all(|(category, _)| *category == UbCheck);
    (library || (!local && !only_ub)).then_some(sink)
}
