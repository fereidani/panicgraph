//! The suppression-aware reachability solver.
//!
//! Suppressing a category does not hide findings, it assumes the panic cannot
//! happen. That assumption has to be applied before propagation, because a
//! caller that only panics through a suppressed callee is genuinely clean, and
//! it has to reach into control flow, because a cleanup block that is only
//! reachable while a suppressed panic unwinds is unreachable too.

use std::collections::VecDeque;

use anyhow::{Result, ensure};

use crate::{
    category::{ALL, Category, CategorySet, Termination},
    graph::{FuncId, Graph},
    model::{Body, CallSite, Guard, UnwindOrigin},
    select::Selection,
};

/// Which optional edges the solver follows.
#[derive(Debug, Clone, Copy)]
pub struct Edges {
    /// Whether to follow vtable and function pointer calls. Generic and
    /// unresolved calls are always followed, so unread code stays reported.
    pub follow_inexact: bool,
    /// Whether to follow the expanded candidate targets of those calls.
    ///
    /// Candidates sharpen the answer, they do not close it: the unresolved
    /// edge stays alongside them, so the assumed category remains either
    /// way.
    pub candidates: bool,
}

impl Default for Edges {
    fn default() -> Self {
        Self {
            follow_inexact: true,
            candidates: false,
        }
    }
}

/// What the user wants assumed impossible.
#[derive(Debug, Clone, Copy)]
pub struct Policy {
    /// Categories treated as though they cannot occur.
    pub suppressed: CategorySet,
    /// Which optional edges to follow.
    pub edges: Edges,
}

impl Default for Policy {
    fn default() -> Self {
        Self {
            suppressed: CategorySet::oom(),
            edges: Edges::default(),
        }
    }
}

impl Policy {
    /// Whether the policy admits this edge.
    #[must_use]
    pub const fn follows(&self, call: &CallSite) -> bool {
        if call.candidate && !self.edges.candidates {
            return false;
        }
        self.edges.follow_inexact || !call.kind.is_indirect()
    }
}

/// The solved state of one function.
///
/// The two planes exist for the unwind barrier: a catch contains what
/// unwinds and nothing else, so which way a panic terminates has to travel
/// with its category.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NodeState {
    /// Categories this function can raise by unwinding, after suppression.
    pub unwind: CategorySet,
    /// Categories this function can raise by aborting, after suppression.
    pub abort: CategorySet,
}

impl NodeState {
    /// Every category the function can raise.
    #[must_use]
    pub const fn enabled(self) -> CategorySet {
        self.unwind.union(self.abort)
    }

    /// Whether the function can unwind into its caller's cleanup blocks.
    #[must_use]
    pub const fn unwinds(self) -> bool {
        !self.unwind.is_empty()
    }
}

/// Which sites and calls of one body are reachable under a policy.
#[derive(Debug, Clone, Default)]
pub struct Activity {
    /// Reachability of each entry in [`Body::sites`].
    pub sites: Vec<bool>,
    /// Reachability of each entry in [`Body::calls`].
    pub calls: Vec<bool>,
}

impl Activity {
    /// Whether the site at `index` is reachable. An index the body does not
    /// have is not.
    #[must_use]
    pub fn site(&self, index: usize) -> bool {
        self.sites.get(index).copied().unwrap_or(false)
    }

    /// Whether the call at `index` is reachable. An index the body does not
    /// have is not.
    #[must_use]
    pub fn call(&self, index: usize) -> bool {
        self.calls.get(index).copied().unwrap_or(false)
    }
}

/// Shared evaluation logic, used both while solving and while explaining.
struct Eval<'a> {
    graph: &'a Graph,
    policy: Policy,
    states: &'a [NodeState],
}

impl Eval<'_> {
    /// The state a target the analysis cannot read contributes.
    ///
    /// Unknown code may unwind or abort, so the category sits in both
    /// planes: a barrier contains the first possibility but not the second.
    const fn unreadable(&self, category: Category) -> NodeState {
        let live =
            CategorySet::single(category).difference(self.policy.suppressed);
        NodeState {
            unwind: live,
            abort: live,
        }
    }

    /// Computes one function's state from the current state of its callees.
    fn evaluate(&self, id: FuncId) -> NodeState {
        let body = self.graph.body(id);
        if body.opaque {
            // An opaque body is unknown, not proven clean.
            return self.unreadable(body.unreadable());
        }

        let activity = self.activity(body);
        let mut state = NodeState::default();

        for (i, site) in body.sites.iter().enumerate() {
            if !activity.sites[i]
                || self.policy.suppressed.contains(site.category)
            {
                continue;
            }
            // A panic the function catches itself does not leave it.
            if site.contained && site.termination == Termination::Unwind {
                continue;
            }
            // A panic that cannot unwind out of its function reaches callers
            // as an abort.
            if site.termination == Termination::Unwind && !site.terminates {
                state.unwind.insert(site.category);
            } else {
                state.abort.insert(site.category);
            }
        }

        for (i, call) in body.calls.iter().enumerate() {
            if !activity.calls[i] || !self.policy.follows(call) {
                continue;
            }
            let callee = self.callee_state(call);
            // A barrier contains the callee's unwinding panics, and a
            // terminating call turns them into aborts. Aborts cross every
            // barrier.
            if !call.barrier {
                if call.terminates {
                    state.abort = state.abort.union(callee.unwind);
                } else {
                    state.unwind = state.unwind.union(callee.unwind);
                }
            }
            state.abort = state.abort.union(callee.abort);
        }

        state
    }

    /// Determines which sites and calls of a body are reachable.
    ///
    /// Ordinary control flow is reachable unconditionally. Cleanup paths are
    /// reachable only while the panic that unwinds into them is enabled, so
    /// this runs to a local fixpoint.
    fn activity(&self, body: &Body) -> Activity {
        let mut act = Activity {
            sites: vec![false; body.sites.len()],
            calls: vec![false; body.calls.len()],
        };
        // Each productive round sets at least one flag, and flags never
        // clear, so the number of flags bounds the number of rounds.
        let rounds = body.sites.len() + body.calls.len();
        for _ in 0..=rounds {
            let mut changed = false;
            for i in 0..body.sites.len() {
                if !act.sites[i]
                    && self.guard_live(&body.sites[i].guard, body, &act)
                {
                    act.sites[i] = true;
                    changed = true;
                }
            }
            for i in 0..body.calls.len() {
                if !act.calls[i]
                    && self.guard_live(&body.calls[i].guard, body, &act)
                {
                    act.calls[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        act
    }

    /// Evaluates a reachability guard against the current local activity.
    fn guard_live(&self, guard: &Guard, body: &Body, act: &Activity) -> bool {
        if guard.normal {
            return true;
        }
        guard.origins.iter().any(|origin| match *origin {
            UnwindOrigin::Site(i) => {
                let i = i as usize;
                body.sites.get(i).is_some_and(|site| {
                    act.sites[i]
                        && site.termination == Termination::Unwind
                        && !self.policy.suppressed.contains(site.category)
                })
            }
            UnwindOrigin::Call(i) => {
                let i = i as usize;
                body.calls.get(i).is_some_and(|call| {
                    act.calls[i]
                        && self.policy.follows(call)
                        && !call.barrier
                        && self.callee_state(call).unwinds()
                })
            }
        })
    }

    /// The current state of a call's target.
    fn callee_state(&self, call: &CallSite) -> NodeState {
        let Some(key) = &call.callee else {
            // An unresolved target is assumed panicking, under the name of
            // whatever stopped the resolution, and it may unwind.
            return self.unreadable(call.kind.assumed_category());
        };
        self.graph
            .id_of(key)
            .map_or_else(NodeState::default, |id| self.states[id.index()])
    }
}

/// The result of solving a graph under one policy.
#[derive(Debug)]
pub struct Solution {
    states: Vec<NodeState>,
    policy: Policy,
}

impl Solution {
    /// The categories a function can raise under the solved policy.
    #[must_use]
    pub fn enabled(&self, id: FuncId) -> CategorySet {
        self.states[id.index()].enabled()
    }

    /// Whether a function can unwind under the solved policy.
    #[must_use]
    pub fn unwinds(&self, id: FuncId) -> bool {
        self.states[id.index()].unwinds()
    }

    /// The categories of a callee that are visible through a call.
    ///
    /// A barrier call contains the callee's unwinding panics, so only the
    /// aborting ones are seen through it.
    #[must_use]
    pub fn through(&self, call: &CallSite, callee: FuncId) -> CategorySet {
        let state = self.states[callee.index()];
        if call.barrier {
            state.abort
        } else {
            state.enabled()
        }
    }

    /// Whether a function raises nothing the user asked to see.
    #[must_use]
    pub fn is_clean(&self, id: FuncId) -> bool {
        self.states[id.index()].enabled().is_empty()
    }

    /// The policy this solution was produced under.
    #[must_use]
    pub const fn policy(&self) -> Policy {
        self.policy
    }

    /// Which sites and calls of a function are reachable under the policy.
    #[must_use]
    pub fn activity(&self, graph: &Graph, id: FuncId) -> Activity {
        let eval = Eval {
            graph,
            policy: self.policy,
            states: &self.states,
        };
        eval.activity(graph.body(id))
    }

    /// Whether the policy admits an edge.
    #[must_use]
    pub const fn follows(&self, call: &CallSite) -> bool {
        self.policy.follows(call)
    }

    /// How many functions the selection shows are clean only because of the
    /// policy.
    ///
    /// A function that raises nothing whatever is assumed is not one the
    /// suppression cleared, so the answer is the difference between two
    /// solutions rather than a count of the clean ones. That costs a second
    /// fixpoint over the graph, which is why callers ask for it only when
    /// they are about to say something about it. Functions are counted by
    /// the names the report prints.
    ///
    /// # Errors
    ///
    /// Returns an error if the second fixpoint does not converge.
    pub fn cleared_by_suppression(
        &self,
        graph: &Graph,
        selection: Selection,
    ) -> Result<usize> {
        let bare = Solver::new(
            graph,
            Policy {
                suppressed: CategorySet::EMPTY,
                edges: self.policy.edges,
            },
        )
        .solve()?;
        let now = selection.raised(graph, |id| self.enabled(id));
        let before = selection.raised(graph, |id| bare.enabled(id));
        Ok(now
            .iter()
            .filter(|(name, raised)| {
                raised.is_empty()
                    && before.get(*name).is_some_and(|held| !held.is_empty())
            })
            .count())
    }
}

/// Solves a graph under one suppression policy.
pub struct Solver<'g> {
    graph: &'g Graph,
    policy: Policy,
    states: Vec<NodeState>,
}

impl<'g> Solver<'g> {
    /// Prepares a solver over `graph`.
    #[must_use]
    pub fn new(graph: &'g Graph, policy: Policy) -> Self {
        Self {
            graph,
            policy,
            states: vec![NodeState::default(); graph.len()],
        }
    }

    /// Runs the fixpoint to convergence.
    ///
    /// # Errors
    ///
    /// Returns an error if the iteration bound is exceeded, which would mean
    /// the transfer function stopped being monotone.
    pub fn solve(mut self) -> Result<Solution> {
        let n = self.graph.len();
        let mut queued = vec![true; n];
        let mut queue: VecDeque<FuncId> =
            (0..n).map(FuncId::from_index).collect();

        // Termination: a node's state only ever grows, since a category is
        // added to a plane and never taken out of it. Each accepted update
        // therefore sets at least one bit that was clear, and a node holds
        // one bit per category in each of the two termination planes, so
        // that is how many the graph has to give.
        let bound = n.saturating_mul(2 * ALL.len()).saturating_add(1);
        let mut updates = 0usize;

        while let Some(id) = queue.pop_front() {
            queued[id.index()] = false;
            let next = {
                let eval = Eval {
                    graph: self.graph,
                    policy: self.policy,
                    states: &self.states,
                };
                eval.evaluate(id)
            };
            if next == self.states[id.index()] {
                continue;
            }
            self.states[id.index()] = next;
            updates += 1;
            ensure!(
                updates <= bound,
                "panic propagation failed to converge after {updates} \
                 updates over {n} functions"
            );
            for &caller in self.graph.callers(id) {
                if !queued[caller.index()] {
                    queued[caller.index()] = true;
                    queue.push_back(caller);
                }
            }
        }

        Ok(Solution {
            states: self.states,
            policy: self.policy,
        })
    }
}
