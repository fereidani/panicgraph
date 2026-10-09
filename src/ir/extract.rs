//! Reads the facts of a crate out of its LLVM IR.
//!
//! Each function the IR defines becomes a body: the panics its calls reach
//! and the calls it makes, each with the circumstances it runs in. With
//! debug information the bodies of the functions that were inlined away are
//! rebuilt as well, from the chain of source functions every surviving call
//! was inlined through, so a function the optimizer folded into its callers
//! is still a function with a verdict of its own.

use super::{
    acc::Accumulator,
    cfg::Cfg,
    classify::{Classifier, aborts},
    debug::Frame,
    events::{Context, Event, Placed, Raised, edge, gather},
    module::Function,
    names, parse,
};
use crate::{
    Body, CallSite, EdgeKind, FuncKey, Guard, Termination, UnwindOrigin,
    util::{Map, Set},
};

/// Who a module belongs to.
#[derive(Debug, Clone)]
pub struct Options {
    /// The crate the module was compiled from.
    pub krate: String,
    /// Whether that crate is the one under analysis, rather than one of
    /// its dependencies.
    pub primary: bool,
}

/// Collects the bodies of one crate from the modules it was compiled to.
#[derive(Debug)]
pub struct Extractor {
    options: Options,
    bodies: Vec<Accumulator>,
    index: Map<String, usize>,
    foreign: Set<String>,
}

impl Extractor {
    /// Starts collecting for a crate.
    #[must_use]
    pub fn new(options: Options) -> Self {
        Self {
            options,
            bodies: Vec::new(),
            index: Map::default(),
            foreign: Set::default(),
        }
    }

    /// Reads one module of the crate.
    ///
    /// A crate compiled to several modules is read module by module, and a
    /// function that appears in more than one is merged into one body.
    pub fn add_module(&mut self, source: &str) {
        let module = parse(source);
        let krate = self.options.krate.clone();
        let classifier = Classifier::new(&module, &krate, self.options.primary);
        let mut ctx = Context {
            module: &module,
            classifier,
            logical: Map::default(),
        };
        for func in &module.functions {
            self.function(&mut ctx, func);
        }
        let mut aliases: Vec<_> = module.aliases.iter().collect();
        aliases.sort_unstable();
        for (alias, target) in aliases {
            self.alias(&ctx, alias, target);
        }
    }

    /// The bodies collected, in the order the functions were met.
    #[must_use]
    pub fn finish(self) -> Vec<Body> {
        let mut out: Vec<Body> = self
            .bodies
            .into_iter()
            .map(Accumulator::into_body)
            .collect();
        let mut foreign: Vec<&String> = self
            .foreign
            .iter()
            .filter(|name| !self.index.contains_key(*name))
            .collect();
        foreign.sort_unstable();
        for name in foreign {
            let display = names::display(name);
            let mut body = Body::opaque(
                FuncKey(name.clone()),
                display,
                self.options.krate.clone(),
            );
            body.foreign = true;
            out.push(body);
        }
        out
    }

    /// The body for a key, made when there is none yet.
    ///
    /// `symbol` is the function the body describes, which its readable
    /// name, its crate and whether it is local are taken from, and
    /// `described` is the metadata id of its debug description, which says
    /// where it starts. The key is the symbol for a function that is
    /// defined, and says whose copy it is for one that was inlined.
    fn body(
        &mut self,
        ctx: &Context<'_, '_>,
        key: &str,
        (symbol, described): (&str, Option<u32>),
    ) -> usize {
        if let Some(&at) = self.index.get(key) {
            return at;
        }
        let at = self.bodies.len();
        self.bodies
            .push(Accumulator::new(self.fresh(ctx, key, symbol, described)));
        self.index.insert(key.to_owned(), at);
        at
    }

    /// The crate a function belongs to, and whether it is the one under
    /// analysis.
    ///
    /// A symbol the compiler did not mangle has no crate in it. One this
    /// crate defines, such as an exported function, is the crate's own. The
    /// exception is the entry point the compiler writes around `main`, which
    /// is not code anyone wrote.
    fn owner(&self, symbol: &str, display: &str) -> (String, bool) {
        let options = &self.options;
        if names::is_rust(symbol) {
            let local = options.primary
                && names::defined_in(symbol, display, &options.krate);
            return (names::defining_crate(symbol, display), local);
        }
        (options.krate.clone(), options.primary && symbol != "main")
    }

    fn fresh(
        &self,
        ctx: &Context<'_, '_>,
        key: &str,
        symbol: &str,
        described: Option<u32>,
    ) -> Body {
        let display = names::display(symbol);
        let (krate, local) = self.owner(symbol, &display);
        let mut body = Body::opaque(FuncKey(key.to_owned()), display, krate);
        body.opaque = false;
        body.local = local;
        body.loc = described
            .and_then(|id| ctx.module.debug.subprogram(id))
            .and_then(|sub| ctx.start_of(sub));
        body
    }

    /// An alias is a second name for a function, so calling it calls that.
    fn alias(&mut self, ctx: &Context<'_, '_>, alias: &str, target: &str) {
        let at = self.body(ctx, alias, (alias, None));
        let target = ctx.module.resolve(target);
        let call = edge(
            Some(target),
            names::display(target),
            (EdgeKind::Static, false),
            None,
            false,
        );
        let entry = self.bodies[at].call(call);
        self.bodies[at].allow(entry, &Guard::always());
    }

    fn function(&mut self, ctx: &mut Context<'_, '_>, func: &Function<'_>) {
        let home = self.body(ctx, func.name, (func.name, func.dbg));
        // The copies of inlined functions belong to the function they were
        // inlined into, so none is shared from one function to the next.
        ctx.logical.clear();
        // The compiler's catch is replaced by what it runs at each call, so
        // its own body, which calls through pointers, says nothing.
        if func.name == "__rust_try" {
            return;
        }
        let cfg = Cfg::build(&func.blocks, aborts);
        let mut events = gather(ctx, func, &cfg);
        for event in &mut events {
            self.place(ctx, home, event);
        }
        self.guard(&cfg, &events);
    }

    /// Puts an event's entries into the bodies they belong to.
    ///
    /// The call stands in the function it was written in. Every function it
    /// was inlined into then calls the one inlined into it, at the place the
    /// inlining happened, which rebuilds the calls the optimizer removed.
    fn place(
        &mut self,
        ctx: &mut Context<'_, '_>,
        home: usize,
        event: &mut Event,
    ) {
        let chain = self.chain(ctx, home, &event.frames);
        let level = event.catches.then(|| {
            catching_level(&event.frames, &event.handler, chain.len())
        });
        let first = chain.first().copied().unwrap_or(home);
        let mut entries = Vec::new();
        for mut raised in std::mem::take(&mut event.raised) {
            if level == Some(0) {
                contain(&mut raised);
            }
            entries.push(match raised {
                Raised::Site(site) => self.bodies[first].site(site),
                Raised::Call(call) => {
                    self.note_foreign(&call);
                    self.bodies[first].call(call)
                }
            });
        }
        event.placed.push(Placed {
            body: first,
            entries,
        });
        for (step, pair) in chain.windows(2).enumerate() {
            let (inner, outer) = (pair[0], pair[1]);
            let body = self.bodies[inner].body();
            let kind = if body.display.starts_with("core::ptr::drop_") {
                EdgeKind::Drop
            } else {
                EdgeKind::Static
            };
            let mut call = edge(
                Some(&body.key.0),
                body.display.clone(),
                (kind, level == Some(step + 1)),
                None,
                false,
            );
            call.loc = event
                .frames
                .get(step + 1)
                .and_then(|frame| ctx.frame_loc(frame));
            let entry = self.bodies[outer].call(call);
            event.placed.push(Placed {
                body: outer,
                entries: vec![entry],
            });
        }
    }

    /// The bodies an event's call is in, innermost first.
    ///
    /// Without debug information, or when a frame names no symbol, the
    /// chain is just the function the call is physically in.
    fn chain(
        &mut self,
        ctx: &mut Context<'_, '_>,
        home: usize,
        frames: &[Frame],
    ) -> Vec<usize> {
        let Some((_, inlined)) = frames.split_last() else {
            return vec![home];
        };
        let mut chain = Vec::with_capacity(frames.len());
        for frame in inlined {
            match self.logical(ctx, home, frame) {
                Some(at) => chain.push(at),
                None => return vec![home],
            }
        }
        chain.push(home);
        chain
    }

    /// The body of the function a frame is in.
    fn logical(
        &mut self,
        ctx: &mut Context<'_, '_>,
        home: usize,
        frame: &Frame,
    ) -> Option<usize> {
        if let Some(known) = ctx.logical.get(&frame.subprogram) {
            return *known;
        }
        let symbol = ctx
            .module
            .debug
            .subprogram(frame.subprogram)
            .and_then(|sub| sub.linkage)
            .map(|symbol| ctx.module.resolve(symbol));
        let found = symbol.map(|symbol| {
            // A function that was inlined is not the function. Each copy
            // was folded against the arguments of the place it landed, so
            // it is a body of its own, named after the function it landed
            // in. Sharing one between callers would give each of them the
            // panics the others kept.
            let owner = &self.bodies[home].body().key.0;
            let key = format!("{symbol}@{owner}");
            self.body(ctx, &key, (symbol, Some(frame.subprogram)))
        });
        ctx.logical.insert(frame.subprogram, found);
        found
    }

    fn note_foreign(&mut self, call: &CallSite) {
        if let Some(key) = &call.callee
            && !names::is_rust(&key.0)
        {
            self.foreign.insert(key.0.clone());
        }
    }

    /// Gives every entry the circumstances it runs in.
    ///
    /// A block runs on the ordinary path, or only while a call that unwinds
    /// into it is unwinding. Those calls are entries too, in the same body,
    /// so the guard names them there; a call that was inlined away has been
    /// rebuilt as the call to the function it was inlined into, and that is
    /// what a guard in the function above names.
    fn guard(&mut self, cfg: &Cfg, events: &[Event]) {
        let invoked: Map<usize, usize> = events
            .iter()
            .enumerate()
            .filter(|(_, event)| event.invoke)
            .map(|(at, event)| (event.block, at))
            .collect();
        for event in events {
            let sources = cfg.origins(event.block);
            for placed in &event.placed {
                let mut origins: Vec<UnwindOrigin> = Vec::new();
                for source in sources {
                    let Some(&at) = invoked.get(source) else {
                        continue;
                    };
                    origins.extend(self.origins_in(&events[at], placed.body));
                }
                // A cleanup none of whose causes is in this body cannot be
                // tied to any call here, so it runs as far as this body can
                // tell.
                let normal = cfg.normal(event.block)
                    || (origins.is_empty() && !sources.is_empty());
                let guard = Guard { normal, origins };
                for entry in &placed.entries {
                    self.bodies[placed.body].allow(*entry, &guard);
                }
            }
        }
    }

    /// What the unwinding of an event stands for in a body.
    fn origins_in(&self, event: &Event, body: usize) -> Vec<UnwindOrigin> {
        let mut out = Vec::new();
        for placed in event.placed.iter().filter(|p| p.body == body) {
            for entry in &placed.entries {
                out.extend(self.bodies[body].origin(*entry));
            }
        }
        out
    }
}

/// Marks an entry as stopped where it is, because the function it is in
/// catches the unwind.
fn contain(raised: &mut Raised) {
    match raised {
        Raised::Site(site) => {
            site.contained = site.termination == Termination::Unwind;
        }
        Raised::Call(call) => call.barrier = true,
    }
}

/// How far up the chain of inlined functions an unwind travels before it is
/// caught: the index of the function that holds the catch.
///
/// The function that catches contains both the call that unwinds and the
/// code that handles it, so it is the innermost function the two have in
/// common. When the handler cannot be placed the unwind is taken to travel
/// as far as the function the code ended up in, which can only report more
/// for the functions in between.
fn catching_level(
    frames: &[Frame],
    handler: &[Frame],
    chain_len: usize,
) -> usize {
    let last = chain_len.saturating_sub(1);
    if chain_len != frames.len() {
        return last;
    }
    let mut level = None;
    for (at, (frame, other)) in
        frames.iter().rev().zip(handler.iter().rev()).enumerate()
    {
        if frame.subprogram != other.subprogram {
            break;
        }
        level = Some(frames.len() - 1 - at);
        // Past the function that caught, both were inlined at one place.
        if (frame.line, frame.col) != (other.line, other.col) {
            break;
        }
    }
    level.map_or(last, |level| level.min(last))
}

/// Reads every module of a crate and returns its bodies.
#[must_use]
pub fn extract(options: Options, modules: &[&str]) -> Vec<Body> {
    let mut extractor = Extractor::new(options);
    for source in modules {
        extractor.add_module(source);
    }
    extractor.finish()
}
