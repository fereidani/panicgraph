//! The calls of a function that the analysis records.
//!
//! Every call that is a panic, or a step on the way to one, becomes an
//! event: what it raises, where in the control flow it sits, and the chain
//! of source functions it was inlined through. Placing the event into
//! bodies and giving it a guard come afterwards, once every event of the
//! function is known, because the guard of one event is stated in terms of
//! the others.

use super::{
    acc::Entry,
    cfg::{Cfg, Landing},
    classify::{Classifier, Panic, Target},
    consts::Arguments,
    debug::{Frame, Subprogram},
    module::{Call, Function, Inst, Module},
};
use crate::{
    CallSite, Category, EdgeKind, FuncKey, Guard, Loc, PanicSite, Termination,
    util::Map,
};

/// What the reader knows while it works through one module.
pub struct Context<'m, 'a> {
    /// The module.
    pub module: &'m Module<'a>,
    /// Tells what a call is.
    pub classifier: Classifier<'m, 'a>,
    /// The body of each function the debug metadata names, once made.
    pub logical: Map<u32, Option<usize>>,
}

impl Context<'_, '_> {
    /// The position a frame stands for.
    #[must_use]
    pub fn frame_loc(&self, frame: &Frame) -> Option<Loc> {
        if frame.line == 0 {
            return None;
        }
        Some(Loc {
            file: self.module.debug.file_name(frame.file?)?.to_owned(),
            line: frame.line,
            col: frame.col.max(1),
        })
    }

    /// Where a function starts.
    #[must_use]
    pub fn start_of(&self, sub: &Subprogram<'_>) -> Option<Loc> {
        if sub.line == 0 {
            return None;
        }
        Some(Loc {
            file: self.module.debug.file_name(sub.file?)?.to_owned(),
            line: sub.line,
            col: 1,
        })
    }
}

/// An entry waiting to be put into a body.
#[derive(Debug, Clone)]
pub enum Raised {
    /// A panic.
    Site(PanicSite),
    /// A call.
    Call(CallSite),
}

/// Where an event's entries ended up.
#[derive(Debug)]
pub struct Placed {
    /// The body they are in.
    pub body: usize,
    /// The entries, in that body.
    pub entries: Vec<Entry>,
}

/// One call of a function.
#[derive(Debug)]
pub struct Event {
    /// The block the call is in.
    pub block: usize,
    /// Whether the call is an invoke, and so has a landing pad.
    pub invoke: bool,
    /// Whether the call unwinds into a pad that catches the unwind.
    pub catches: bool,
    /// The functions the code of that handler was written in and inlined
    /// through, when it is known.
    pub handler: Vec<Frame>,
    /// The functions the call was written in and inlined through.
    pub frames: Vec<Frame>,
    /// What the call amounts to.
    pub raised: Vec<Raised>,
    /// The bodies the entries went into.
    pub placed: Vec<Placed>,
}

/// Where an unwind from a call goes.
#[derive(Debug, Clone, Copy)]
struct Flags {
    /// The unwind aborts instead of leaving.
    terminates: bool,
    /// The unwind is stopped at a pad.
    catches: bool,
}

impl Flags {
    fn of(cfg: &Cfg, nounwind: bool, block: usize, invoke: bool) -> Self {
        let landing = if invoke { cfg.landing(block) } else { None };
        Self {
            terminates: landing
                .map_or(nounwind, |landing| landing == Landing::Terminates),
            catches: landing == Some(Landing::Catches),
        }
    }
}

/// Collects the events of a function.
///
/// A block that runs on no path is passed over, and so is the pad that
/// ends the process: what it calls is not a panic of the function's own.
#[must_use]
pub fn gather(
    ctx: &Context<'_, '_>,
    func: &Function<'_>,
    cfg: &Cfg,
) -> Vec<Event> {
    let nounwind = ctx.module.attrs(func.group).nounwind;
    let mut events = Vec::new();
    for (at, block) in func.blocks.iter().enumerate() {
        let live = cfg.normal(at) || !cfg.origins(at).is_empty();
        if !live || cfg.is_terminating(at) {
            continue;
        }
        for inst in &block.insts {
            let Inst::Call(call) = inst else {
                continue;
            };
            let flags = Flags::of(cfg, nounwind, at, call.invoke);
            let handler = if flags.catches {
                handler_frames(ctx, func, cfg, at)
            } else {
                Vec::new()
            };
            events.extend(event(ctx, call, (at, flags), handler));
        }
    }
    events
}

/// The functions the code that handles a caught unwind was written in.
///
/// Any call in the handler will do, since all of it was written in the
/// function that did the catching.
fn handler_frames(
    ctx: &Context<'_, '_>,
    func: &Function<'_>,
    cfg: &Cfg,
    invoker: usize,
) -> Vec<Frame> {
    let mut frames = Vec::new();
    for &at in cfg.handler(invoker) {
        let Some(block) = func.blocks.get(at) else {
            continue;
        };
        for inst in &block.insts {
            if let Inst::Call(call) = inst
                && let Some(location) = call.dbg
            {
                ctx.module.debug.frames(location, &mut frames);
                if !frames.is_empty() {
                    return frames;
                }
            }
        }
    }
    frames
}

fn event(
    ctx: &Context<'_, '_>,
    call: &Call<'_>,
    (block, flags): (usize, Flags),
    handler: Vec<Frame>,
) -> Option<Event> {
    let mut frames = Vec::new();
    if let Some(location) = call.dbg {
        ctx.module.debug.frames(location, &mut frames);
    }
    let target = ctx.classifier.classify(call, &frames);
    let written = frames.first().and_then(|frame| ctx.frame_loc(frame));
    let raised = raise(ctx, call, target, flags, written);
    if raised.is_empty() {
        return None;
    }
    Some(Event {
        block,
        invoke: call.invoke,
        catches: flags.catches,
        handler,
        frames,
        raised,
        placed: Vec::new(),
    })
}

/// The entries a call stands for.
fn raise(
    ctx: &Context<'_, '_>,
    call: &Call<'_>,
    target: Target<'_>,
    flags: Flags,
    written: Option<Loc>,
) -> Vec<Raised> {
    match target {
        Target::Ignore => Vec::new(),
        Target::Panic(panic) => {
            let loc = written
                .or_else(|| Arguments::new(ctx.module, call.args).location());
            sites(&panic, flags, loc.as_ref())
        }
        Target::Call { key, display, kind } => vec![Raised::Call(edge(
            Some(key),
            display,
            (kind, false),
            written,
            flags.terminates,
        ))],
        Target::Indirect(kind) => {
            let shown = match kind {
                EdgeKind::Vtable => "<dyn call>",
                EdgeKind::FnPtr => "<fn pointer>",
                _ => "<unresolved>",
            };
            vec![Raised::Call(edge(
                None,
                shown.to_owned(),
                (kind, false),
                written,
                flags.terminates,
            ))]
        }
        Target::Assembly => vec![Raised::Site(PanicSite {
            category: Category::Foreign,
            termination: Termination::Unwind,
            reason: "runs inline assembly that may unwind".to_owned(),
            sink: None,
            loc: written,
            guard: Guard::default(),
            certain: false,
            terminates: flags.terminates,
            contained: false,
        })],
        Target::Catch { body, handler } => catch(body, handler, written, flags),
    }
}

fn sites(panic: &Panic, flags: Flags, loc: Option<&Loc>) -> Vec<Raised> {
    panic
        .raises
        .iter()
        .map(|&(category, termination)| {
            Raised::Site(PanicSite {
                category,
                termination,
                reason: panic.reason.clone(),
                sink: Some(panic.sink.clone()),
                loc: loc.cloned(),
                guard: Guard::default(),
                certain: false,
                terminates: flags.terminates,
                contained: false,
            })
        })
        .collect()
}

/// A call whose unwinding is stopped at the call, and the handler it runs.
///
/// The compiler builds a catch as a small function that takes the code to
/// run and the code to handle what it throws as pointers. Naming them here,
/// where they are constants, is what keeps the catch from reading as a call
/// through a pointer.
fn catch(
    body: Option<&str>,
    handler: Option<&str>,
    written: Option<Loc>,
    flags: Flags,
) -> Vec<Raised> {
    let inner = body.map_or_else(
        || {
            edge(
                None,
                "<fn pointer>".to_owned(),
                (EdgeKind::FnPtr, true),
                written.clone(),
                false,
            )
        },
        |key| {
            let display = super::names::display(key);
            edge(
                Some(key),
                display,
                (EdgeKind::Static, true),
                written.clone(),
                false,
            )
        },
    );
    let mut out = vec![Raised::Call(inner)];
    if let Some(key) = handler {
        let display = super::names::display(key);
        out.push(Raised::Call(edge(
            Some(key),
            display,
            (EdgeKind::Static, false),
            written,
            flags.terminates,
        )));
    }
    out
}

/// A call to a function, or to something unknown.
///
/// `shape` is what kind of edge it is and whether the unwinding of the
/// callee is stopped at it.
pub fn edge(
    key: Option<&str>,
    display: String,
    shape: (EdgeKind, bool),
    loc: Option<Loc>,
    terminates: bool,
) -> CallSite {
    CallSite {
        callee: key.map(|key| FuncKey(key.to_owned())),
        callee_display: display,
        kind: shape.0,
        loc,
        guard: Guard::default(),
        barrier: shape.1,
        terminates,
        candidate: false,
        sig: None,
        self_ty: None,
    }
}
