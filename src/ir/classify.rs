//! What a call instruction amounts to.
//!
//! A call is a panic when it reaches a panic entry point, an edge of the
//! call graph when it reaches anything else the analysis can name, and
//! nothing when it reaches an operation that cannot raise a panic. The
//! entry points are recognised by the path their symbol demangles to, the
//! same way the sweep of machine code recognises them.

use super::{
    consts::{Arguments, global_in},
    debug::Frame,
    module::{Call, Callee, Module},
    names,
};
use crate::{Category, EdgeKind, Termination, sinks};

/// The crates the standard library is built from.
const LIBRARY: &[&str] = &["core", "alloc", "std"];

/// Runtime and C library functions that cannot raise a panic.
///
/// The allocator shims return a null pointer on failure and leave it to
/// their caller to report it, and the memory functions have nothing to fail.
const BENIGN: &[&str] = &[
    "__rust_alloc",
    "__rust_alloc_zeroed",
    "__rust_dealloc",
    "__rust_realloc",
    "__rust_no_alloc_shim_is_unstable",
    "__rust_no_alloc_shim_is_unstable_v2",
    "__rust_probestack",
    "rust_eh_personality",
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "bcmp",
    "strlen",
];

/// The function the compiler builds around a catch.
const CATCH: &str = "__rust_try";

/// A panic a call raises.
#[derive(Debug, Clone)]
pub struct Panic {
    /// What reaching the entry point raises.
    pub raises: Vec<(Category, Termination)>,
    /// Why, in words.
    pub reason: String,
    /// The path of the entry point.
    pub sink: String,
}

/// What a call instruction is to the analysis.
#[derive(Debug, Clone)]
pub enum Target<'a> {
    /// Nothing the analysis follows.
    Ignore,
    /// A panic entry point.
    Panic(Panic),
    /// A call to a function the analysis can name.
    Call {
        /// The symbol.
        key: &'a str,
        /// The readable path.
        display: String,
        /// Whether it is drop glue or an ordinary call.
        kind: EdgeKind,
    },
    /// A call through a value, or to something unreadable.
    Indirect(EdgeKind),
    /// Inline assembly that may unwind.
    Assembly,
    /// A catch around a call.
    Catch {
        /// The function that runs inside the catch.
        body: Option<&'a str>,
        /// The function that handles what was caught.
        handler: Option<&'a str>,
    },
}

/// Whether a function is one that ends the process.
///
/// A pad that calls one of these terminates an unwind rather than catching
/// it.
#[must_use]
pub fn aborts(name: &str) -> bool {
    // Demangling costs more than looking for the words, and almost no call
    // in a cleanup region is to one of these.
    if !["panic_in_cleanup", "panic_cannot_unwind", "abort"]
        .iter()
        .any(|word| name.contains(word))
    {
        return false;
    }
    let display = names::display(name);
    LIBRARY.contains(&names::defining_crate(name, &display).as_str())
        && matches!(
            names::leaf(&display),
            "panic_in_cleanup" | "panic_cannot_unwind" | "abort"
        )
}

/// Classifies the calls of one module.
pub struct Classifier<'m, 'a> {
    module: &'m Module<'a>,
    krate: &'m str,
    primary: bool,
}

impl<'m, 'a> Classifier<'m, 'a> {
    /// Prepares to classify calls in `module`, which belongs to `krate`.
    ///
    /// `primary` says whether that crate is the one under analysis, because
    /// a function by a funnel's name only counts as one when it is not.
    #[must_use]
    pub const fn new(
        module: &'m Module<'a>,
        krate: &'m str,
        primary: bool,
    ) -> Self {
        Self {
            module,
            krate,
            primary,
        }
    }

    /// Works out what a call is.
    #[must_use]
    pub fn classify(&self, call: &Call<'a>, frames: &[Frame]) -> Target<'a> {
        match call.callee {
            Callee::Asm { unwinds } => {
                if unwinds {
                    Target::Assembly
                } else {
                    Target::Ignore
                }
            }
            Callee::Unknown => Target::Indirect(EdgeKind::Unresolved),
            Callee::Indirect { vtable } => Target::Indirect(if vtable {
                EdgeKind::Vtable
            } else {
                EdgeKind::FnPtr
            }),
            Callee::Direct(name) => self.direct(call, name, frames),
        }
    }

    fn direct(
        &self,
        call: &Call<'a>,
        name: &'a str,
        frames: &[Frame],
    ) -> Target<'a> {
        let name = self.module.resolve(name);
        if name.starts_with("llvm.") {
            return self.intrinsic(name, frames);
        }
        if name == CATCH {
            let args = Arguments::new(self.module, call.args);
            let part = |at: usize| args.items().get(at).copied();
            return Target::Catch {
                body: part(0).and_then(global_in),
                handler: part(2).and_then(global_in),
            };
        }
        let display = names::display(name);
        let leaf = names::leaf(&display);
        if BENIGN.contains(&leaf) {
            return Target::Ignore;
        }
        let krate = names::defining_crate(name, &display);
        if let Some(panic) = self.panic(call, &display, leaf, &krate, name) {
            return Target::Panic(panic);
        }
        let kind = if display.starts_with("core::ptr::drop_glue")
            || display.starts_with("core::ptr::drop_in_place")
        {
            EdgeKind::Drop
        } else {
            EdgeKind::Static
        };
        Target::Call {
            key: name,
            display,
            kind,
        }
    }

    /// The panic a call to an entry point raises.
    fn panic(
        &self,
        call: &Call<'a>,
        display: &str,
        leaf: &str,
        krate: &str,
        name: &str,
    ) -> Option<Panic> {
        let local =
            self.primary && names::defined_in(name, display, self.krate);
        let named = if LIBRARY.contains(&krate) {
            sinks::lookup(&names::bare(display))
        } else {
            None
        };
        let sink = named.or_else(|| sinks::funnel(leaf, krate, local))?;
        let args = Arguments::new(self.module, call.args);
        let raises = if sink.unwrap_like {
            vec![(Self::discarded(&args), Termination::Unwind)]
        } else {
            sink.raises.to_vec()
        };
        let reason = sink.reason.map_or_else(
            || {
                args.message().map_or_else(
                    || format!("calls {display}"),
                    |text| format!("panics with \"{text}\""),
                )
            },
            str::to_owned,
        );
        Some(Panic {
            raises,
            reason,
            sink: display.to_owned(),
        })
    }

    /// The category of an unwrap, going by the error type it discards.
    ///
    /// The failure path of `Result::unwrap` is handed the error as a trait
    /// object, and the table behind that object names the functions of its
    /// type.
    fn discarded(args: &Arguments<'_, '_>) -> Category {
        for index in 0..args.items().len() {
            for symbol in args.symbols_in(index) {
                let shown = names::display(symbol);
                if shown.contains("PoisonError") {
                    return Category::Poison;
                }
                if shown.contains("core::fmt::Error") {
                    return Category::Fmt;
                }
            }
        }
        Category::Unwrap
    }

    /// What a call to a compiler intrinsic amounts to.
    ///
    /// Intrinsics cannot call back into the program. The one exception that
    /// matters is the trap an `Rc` or `Arc` executes when its count would
    /// overflow, which leaves no symbol behind but is told by the function
    /// it was written in.
    fn intrinsic(&self, name: &str, frames: &[Frame]) -> Target<'a> {
        if !matches!(name, "llvm.trap" | "llvm.debugtrap") {
            return Target::Ignore;
        }
        let counting = frames.iter().any(|frame| {
            self.module
                .debug
                .subprogram(frame.subprogram)
                .and_then(|sub| sub.linkage)
                .is_some_and(|symbol| {
                    // The modules have been split and renamed between
                    // releases, so only how their paths begin is relied on.
                    let shown = names::display(symbol);
                    shown.contains("alloc::rc") || shown.contains("alloc::sync")
                })
        });
        if !counting {
            return Target::Ignore;
        }
        Target::Panic(Panic {
            raises: vec![(Category::RefCountOverflow, Termination::Abort)],
            reason: "the reference count would overflow".to_owned(),
            sink: "core::intrinsics::abort".to_owned(),
        })
    }
}
