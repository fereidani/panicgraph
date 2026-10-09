//! A function body as it is put together.
//!
//! The same function can be read many times: once where it is defined and
//! once for every place it was inlined, and again in every module of its
//! crate that carries a copy. Each reading adds to one body, and an entry
//! that says what an earlier one said is merged into it rather than listed
//! again, so a body stays as small as the facts in it.

use crate::{
    Body, CallSite, Category, EdgeKind, Guard, PanicSite, Termination,
    UnwindOrigin, util::Map,
};

/// One entry of a body, by where it sits in the body's lists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Entry {
    /// An index into [`Body::sites`].
    Site(usize),
    /// An index into [`Body::calls`].
    Call(usize),
}

type SiteKey = (Category, Termination, Option<String>, Option<String>);
type CallKey = (Option<String>, EdgeKind, Option<String>);

/// A body that entries are still being added to.
#[derive(Debug)]
pub struct Accumulator {
    body: Body,
    sites: Map<SiteKey, usize>,
    calls: Map<CallKey, usize>,
}

impl Accumulator {
    /// Starts an empty body.
    #[must_use]
    pub fn new(body: Body) -> Self {
        Self {
            body,
            sites: Map::default(),
            calls: Map::default(),
        }
    }

    /// The body so far.
    #[must_use]
    pub const fn body(&self) -> &Body {
        &self.body
    }

    /// Finishes the body.
    #[must_use]
    pub fn into_body(self) -> Body {
        self.body
    }

    /// Adds a panic, or finds the entry that already says the same.
    ///
    /// Where two readings disagree about whether the panic stays inside the
    /// function, the weaker claim wins: it is only said to when every
    /// reading says so.
    pub fn site(&mut self, site: PanicSite) -> Entry {
        let key = (
            site.category,
            site.termination,
            site.sink.clone(),
            site.loc.as_ref().map(ToString::to_string),
        );
        if let Some(&at) = self.sites.get(&key) {
            if let Some(held) = self.body.sites.get_mut(at) {
                held.terminates &= site.terminates;
            }
            return Entry::Site(at);
        }
        let at = self.body.sites.len();
        self.sites.insert(key, at);
        self.body.sites.push(site);
        Entry::Site(at)
    }

    /// Adds a call, or finds the entry that already says the same.
    pub fn call(&mut self, call: CallSite) -> Entry {
        let key = (
            call.callee.as_ref().map(ToString::to_string),
            call.kind,
            call.loc.as_ref().map(ToString::to_string),
        );
        if let Some(&at) = self.calls.get(&key) {
            if let Some(held) = self.body.calls.get_mut(at) {
                held.barrier &= call.barrier;
                held.terminates &= call.terminates;
            }
            return Entry::Call(at);
        }
        let at = self.body.calls.len();
        self.calls.insert(key, at);
        self.body.calls.push(call);
        Entry::Call(at)
    }

    /// Lets an entry run in one more circumstance.
    pub fn allow(&mut self, entry: Entry, guard: &Guard) {
        let held = match entry {
            Entry::Site(at) => {
                self.body.sites.get_mut(at).map(|s| &mut s.guard)
            }
            Entry::Call(at) => {
                self.body.calls.get_mut(at).map(|c| &mut c.guard)
            }
        };
        let Some(held) = held else {
            return;
        };
        held.normal |= guard.normal;
        for origin in &guard.origins {
            if !held.origins.contains(origin) {
                held.origins.push(*origin);
            }
        }
    }

    /// What the unwinding of an entry stands for, in a guard.
    ///
    /// A panic that aborts leaves nothing to unwind into a cleanup, so it
    /// stands for nothing.
    #[must_use]
    pub fn origin(&self, entry: Entry) -> Option<UnwindOrigin> {
        match entry {
            Entry::Call(at) => Some(UnwindOrigin::Call(index(at))),
            Entry::Site(at) => {
                let site = self.body.sites.get(at)?;
                (site.termination == Termination::Unwind)
                    .then(|| UnwindOrigin::Site(index(at)))
            }
        }
    }
}

fn index(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}
