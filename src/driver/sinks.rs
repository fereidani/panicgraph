//! Classification of the functions that actually raise panics.
//!
//! Panic entry points are matched by `DefId`, resolved through the crate name
//! and the unrendered def path. Matching the rendered path string is not
//! reliable: `core::option::unwrap_failed` prints as `std::option::
//! unwrap_failed` once `std` is in the crate graph.

use panicgraph::{Category, Termination, util::Map};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    ty::{self, TyCtxt},
};
use rustc_span::Symbol;

/// A panic entry point and what reaching it raises.
///
/// Most entry points raise exactly one panic. A funnel raises one of two,
/// decided at run time, and both are recorded so that suppressing one
/// cannot silently clear the other.
#[derive(Debug, Clone, Copy)]
pub struct Sink {
    first: (Category, Termination),
    second: Option<(Category, Termination)>,
}

impl Sink {
    /// Every panic reaching this entry point can raise.
    pub fn raises(self) -> impl Iterator<Item = (Category, Termination)> {
        std::iter::once(self.first).chain(self.second)
    }

    /// The category of the first panic the sink raises.
    pub const fn category(self) -> Category {
        self.first.0
    }

    /// Whether the sink raises exactly one panic, of this category.
    fn is_only(self, category: Category) -> bool {
        self.second.is_none() && self.first.0 == category
    }
}

const fn unwind(category: Category) -> Sink {
    Sink {
        first: (category, Termination::Unwind),
        second: None,
    }
}

const fn abort(category: Category) -> Sink {
    Sink {
        first: (category, Termination::Abort),
        second: None,
    }
}

/// A sink that raises either of two panics, decided at run time.
const fn funnel(first: Sink, second: Sink) -> Sink {
    Sink {
        first: first.first,
        second: Some(second.first),
    }
}

/// Entry points identified by crate name and def path, grouped by the sink
/// each one stands for.
///
/// Names drift between compiler releases, so several historical spellings are
/// listed. An entry that no longer exists simply never matches.
const EXACT: &[(Sink, &[(&str, &str)])] = &[
    (
        unwind(Category::Explicit),
        &[
            ("core", "panicking::panic"),
            ("core", "panicking::panic_fmt"),
            ("core", "panicking::panic_str"),
            ("core", "panicking::panic_explicit"),
            ("core", "panicking::panic_display"),
            ("core", "panicking::assert_failed_inner"),
        ],
    ),
    (
        abort(Category::Explicit),
        &[
            ("core", "panicking::panic_nounwind"),
            ("core", "panicking::panic_nounwind_fmt"),
            ("core", "panicking::panic_cannot_unwind"),
        ],
    ),
    (
        unwind(Category::Index),
        &[
            ("core", "panicking::panic_bounds_check"),
            ("core", "slice::index::slice_index_fail"),
            ("core", "slice::index::slice_start_index_len_fail"),
            ("core", "slice::index::slice_end_index_len_fail"),
            ("core", "slice::index::slice_index_order_fail"),
            // The report a failed range check ends in, where a recent
            // library keeps the choice of message behind one function.
            ("core", "slice::index::report"),
        ],
    ),
    (
        unwind(Category::Unwrap),
        &[
            ("core", "option::unwrap_failed"),
            ("core", "option::expect_failed"),
            ("core", "result::unwrap_failed"),
        ],
    ),
    (
        unwind(Category::StrBoundary),
        &[("core", "str::slice_error_fail")],
    ),
    (
        unwind(Category::Borrow),
        &[
            ("core", "cell::panic_already_borrowed"),
            ("core", "cell::panic_already_mutably_borrowed"),
        ],
    ),
    (
        unwind(Category::CapacityOverflow),
        &[("alloc", "raw_vec::capacity_overflow")],
    ),
    // The single funnel behind every infallible reserve or grow. It raises a
    // capacity overflow or hands the layout to the allocation error handler,
    // and which one is decided at run time, so it stands for both.
    (
        funnel(
            unwind(Category::CapacityOverflow),
            abort(Category::AllocFailure),
        ),
        &[
            ("alloc", "raw_vec::handle_error"),
            ("alloc", "raw_vec::handle_reserve"),
        ],
    ),
    (
        abort(Category::AllocFailure),
        &[
            ("alloc", "alloc::handle_alloc_error"),
            ("std", "alloc::handle_alloc_error"),
        ],
    ),
    // The rethrow and legacy entry points. Raising a caught payload again is
    // a panic in its own right; what the payload was is decided at run time,
    // so the raise is the fact to report, not a body to see through.
    (
        unwind(Category::Explicit),
        &[
            ("std", "panic::resume_unwind"),
            ("std", "panicking::resume_unwind"),
            ("std", "panicking::rust_panic_without_hook"),
            ("std", "panicking::begin_panic"),
            ("std", "rt::begin_panic"),
        ],
    ),
];

/// Functions that raise one kind of panic, by the last segment of their
/// path.
///
/// Third party collections carry their own allocation failure funnels, for
/// example hashbrown's `Fallibility::capacity_overflow`. Suppressing
/// allocation panics has to reach those too, otherwise every crate using a
/// hash map keeps reporting allocation noise.
const FUNNELS: &[(&str, Sink)] = &[
    ("capacity_overflow", unwind(Category::CapacityOverflow)),
    ("handle_alloc_error", abort(Category::AllocFailure)),
    ("alloc_err", abort(Category::AllocFailure)),
    ("oom", abort(Category::AllocFailure)),
    ("panic_arc_overflow", unwind(Category::RefCountOverflow)),
    ("panic_rc_overflow", unwind(Category::RefCountOverflow)),
    // Generated by the standard library's `ub_checks` macro.
    ("precondition_check", abort(Category::UbCheck)),
];

/// The names the intrinsic that aborts has been declared under.
const ABORTS: &[&str] = &["abort", "abort_immediate"];

/// The crates the standard library is built from.
const LIBRARY: &[&str] = &["core", "alloc", "std"];

/// Error types that sharpen an unwrap into a finer category.
///
/// The unwrap funnels take the error as `&dyn Debug`, so the sink itself
/// says nothing about what was discarded. The `Result` method that calls
/// it does, and matching its type is stable where matching a message is
/// not.
const DISCARDED: &[(Category, &str, &str)] = &[
    (Category::Poison, "std", "sync::poison::PoisonError"),
    (Category::Fmt, "core", "fmt::Error"),
];

/// Resolves panic entry points and caches the answer per `DefId`.
#[derive(Default)]
pub struct SinkTable {
    cache: Map<DefId, Option<Sink>>,
}

impl SinkTable {
    /// Classifies a function, returning `None` when it is not a panic entry
    /// point.
    pub fn get(&mut self, tcx: TyCtxt<'_>, did: DefId) -> Option<Sink> {
        *self
            .cache
            .entry(did)
            .or_insert_with(|| Self::classify(tcx, did))
    }

    /// Whether a function is a panic entry point, without keeping the
    /// answer.
    ///
    /// The folder asks about a handful of calls rather than every one, so
    /// it reads the classification where it stands instead of holding the
    /// table the extraction builds.
    pub fn is_sink(tcx: TyCtxt<'_>, did: DefId) -> bool {
        Self::classify(tcx, did).is_some()
    }

    /// Whether an intrinsic of this name is the one that aborts.
    pub fn is_abort(name: Symbol) -> bool {
        ABORTS.contains(&name.as_str())
    }

    /// Works out whether a function raises a panic, and of what kind.
    fn classify(tcx: TyCtxt<'_>, did: DefId) -> Option<Sink> {
        let krate = tcx.crate_name(did.krate);
        let krate = krate.as_str();
        let path = Self::def_path(tcx, did);

        for (sink, entries) in EXACT {
            if entries.iter().any(|(k, p)| *k == krate && *p == path) {
                return Some(*sink);
            }
        }

        // Anything else inside the panic machinery still raises a panic.
        if krate == "core" && path.starts_with("panicking::") {
            return Some(unwind(Category::Explicit));
        }

        // Panics written in a readable funnel take its category where they
        // are recorded; an unreadable funnel is classified by its name.
        if !tcx.is_mir_available(did)
            && let Some(sink) = Self::funnel(tcx, did)
        {
            return Some(sink);
        }

        Self::opaque_divergence(tcx, did, krate)
    }

    /// The panic a function raises when its name marks it as a funnel.
    ///
    /// Names count in the standard library and in dependencies. A local
    /// function named `oom` may index or unwrap, and filing those panics
    /// under a category suppressed by default would hide them. Only the
    /// standard library's macro generates `precondition_check`.
    pub fn funnel(tcx: TyCtxt<'_>, did: DefId) -> Option<Sink> {
        let leaf = tcx.opt_item_name(did)?;
        let &(_, sink) =
            FUNNELS.iter().find(|(name, _)| *name == leaf.as_str())?;
        let library = LIBRARY.contains(&tcx.crate_name(did.krate).as_str());
        let foreign = !did.is_local() && !sink.is_only(Category::UbCheck);
        (library || foreign).then_some(sink)
    }

    /// Classifies a core library function that cannot return and cannot be
    /// read.
    ///
    /// The cold helper a container calls to report a failed check is neither
    /// generic nor inlinable, so the shipped library keeps no body for it and
    /// the analysis would otherwise call the panic inside `copy_from_slice`
    /// unclassified. Nothing in `core` or `alloc` diverges except by
    /// panicking, so the signature alone settles it. The rule is confined to
    /// those two crates because `std` also owns `exit` and `abort`, which
    /// diverge without raising anything.
    ///
    /// An intrinsic is left out. It has no body because the compiler supplies
    /// the operation, not because the library hides one, and the one that
    /// aborts is a panic only where the reference counting code calls it.
    fn opaque_divergence(
        tcx: TyCtxt<'_>,
        did: DefId,
        krate: &str,
    ) -> Option<Sink> {
        if !matches!(krate, "core" | "alloc") {
            return None;
        }
        if !matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn) {
            return None;
        }
        if tcx.is_mir_available(did) || tcx.intrinsic(did).is_some() {
            return None;
        }
        if !tcx
            .fn_sig(did)
            .skip_binder()
            .skip_binder()
            .output()
            .is_never()
        {
            return None;
        }
        let aborts = tcx
            .codegen_fn_attrs(did)
            .flags
            .contains(CodegenFnAttrFlags::NEVER_UNWIND);
        Some(if aborts {
            abort(Category::Explicit)
        } else {
            unwind(Category::Explicit)
        })
    }

    /// The error type `origin` discards, when it is an instance of
    /// `Result::unwrap` or `Result::expect`.
    pub fn discarded_error<'tcx>(
        tcx: TyCtxt<'tcx>,
        origin: ty::Instance<'tcx>,
    ) -> Option<ty::Ty<'tcx>> {
        let did = origin.def_id();
        if tcx.crate_name(did.krate).as_str() != "core" {
            return None;
        }
        if !matches!(
            Self::def_path(tcx, did).as_str(),
            "result::unwrap" | "result::expect"
        ) {
            return None;
        }
        origin.args.get(1)?.as_type()
    }

    /// Sharpens an unwrap by the error type it discards.
    ///
    /// Unwrapping a poisoned lock result is a poison panic, and unwrapping a
    /// formatting result is a formatting one.
    pub fn refine_unwrap<'tcx>(
        tcx: TyCtxt<'tcx>,
        error: ty::Ty<'tcx>,
        sink: Sink,
    ) -> Sink {
        if !sink.is_only(Category::Unwrap) {
            return sink;
        }
        for step in error.walk() {
            let Some(inner) = step.as_type() else {
                continue;
            };
            let ty::Adt(def, _) = inner.kind() else {
                continue;
            };
            let did = def.did();
            let krate = tcx.crate_name(did.krate);
            for (category, wanted_krate, wanted_path) in DISCARDED {
                if krate.as_str() == *wanted_krate
                    && Self::def_path(tcx, did) == *wanted_path
                {
                    return unwind(*category);
                }
            }
        }
        sink
    }

    /// Renders a def path from its segments, without crate qualification.
    pub fn def_path(tcx: TyCtxt<'_>, did: DefId) -> String {
        let mut out = String::new();
        for seg in &tcx.def_path(did).data {
            let Some(name) = seg.data.get_opt_name() else {
                continue;
            };
            if !out.is_empty() {
                out.push_str("::");
            }
            out.push_str(name.as_str());
        }
        out
    }
}
