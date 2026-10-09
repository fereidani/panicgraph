//! Control flow inside one function.
//!
//! What the analysis wants from the graph of blocks is when each block can
//! run. A block on the ordinary path runs whatever happens. A cleanup block
//! runs only while a call that unwinds into it is unwinding, so which calls
//! can reach it is part of when it runs, and suppressing the panic behind
//! one of those calls has to clear the cleanup behind it.

use super::module::{Block, End, Inst};
use crate::util::Map;

/// The most calls whose unwinding is tracked for a single block. Past it the
/// block is taken to run on the ordinary path, which can only report more.
pub const MAX_ORIGINS: usize = 256;

/// Where an unwind that enters a landing pad ends up.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Landing {
    /// It carries on out of the function, after the cleanup has run.
    Resumes,
    /// It is stopped at the pad.
    Catches,
    /// It aborts the process.
    Terminates,
}

/// When each block of a function runs.
#[derive(Debug)]
pub struct Cfg {
    normal: Vec<bool>,
    origins: Vec<Vec<usize>>,
    overflowed: Vec<bool>,
    landings: Map<usize, Landing>,
    handlers: Map<usize, Vec<usize>>,
    terminating: Vec<bool>,
}

impl Cfg {
    /// Works out when each block runs.
    ///
    /// `aborts` says whether a function name is one that ends the process,
    /// which is how a pad that terminates an unwind is told from one that
    /// catches it.
    #[must_use]
    pub fn build(blocks: &[Block<'_>], aborts: impl Fn(&str) -> bool) -> Self {
        let index: Map<&str, usize> = blocks
            .iter()
            .enumerate()
            .map(|(at, block)| (block.label, at))
            .collect();
        let edges: Vec<Vec<(usize, bool)>> = blocks
            .iter()
            .map(|block| {
                block
                    .exits
                    .iter()
                    .filter_map(|exit| {
                        index.get(exit.to).map(|&to| (to, exit.unwind))
                    })
                    .collect()
            })
            .collect();
        let mut cfg = Self {
            normal: flood(&edges, 0),
            origins: vec![Vec::new(); blocks.len()],
            overflowed: vec![false; blocks.len()],
            landings: Map::default(),
            handlers: Map::default(),
            terminating: blocks.iter().map(terminates).collect(),
        };
        cfg.unwinds(blocks, &edges, &aborts);
        cfg
    }

    /// Records, for every block, the calls that unwind into it.
    fn unwinds(
        &mut self,
        blocks: &[Block<'_>],
        edges: &[Vec<(usize, bool)>],
        aborts: &impl Fn(&str) -> bool,
    ) {
        let mut by_dest: Map<usize, Vec<usize>> = Map::default();
        for (at, out) in edges.iter().enumerate() {
            if let Some(&(dest, _)) = out.iter().find(|(_, unwind)| *unwind) {
                by_dest.entry(dest).or_default().push(at);
            }
        }
        let mut dests: Vec<(usize, Vec<usize>)> = by_dest.into_iter().collect();
        dests.sort_unstable_by_key(|(dest, _)| *dest);
        for (dest, invokers) in dests {
            let region = flood(edges, dest);
            let landing = classify(blocks, &region, dest, aborts);
            for &invoker in &invokers {
                self.landings.insert(invoker, landing);
            }
            if landing == Landing::Catches {
                let inside = region
                    .iter()
                    .enumerate()
                    .filter_map(|(at, inside)| inside.then_some(at))
                    .collect();
                for &invoker in &invokers {
                    self.handlers.insert(invoker, Vec::clone(&inside));
                }
            }
            for (at, inside) in region.iter().enumerate() {
                if *inside {
                    self.record(at, &invokers);
                }
            }
        }
    }

    fn record(&mut self, block: usize, invokers: &[usize]) {
        let Some(list) = self.origins.get_mut(block) else {
            return;
        };
        if list.len() + invokers.len() > MAX_ORIGINS {
            list.clear();
            if let Some(flag) = self.overflowed.get_mut(block) {
                *flag = true;
            }
            return;
        }
        if self.overflowed.get(block).copied().unwrap_or(false) {
            return;
        }
        list.extend_from_slice(invokers);
    }

    /// Whether the block runs on the ordinary path.
    ///
    /// A block with too many unwinding callers to track counts as running
    /// on it, which is the answer that reports more rather than less.
    #[must_use]
    pub fn normal(&self, block: usize) -> bool {
        self.normal.get(block).copied().unwrap_or(false)
            || self.overflowed.get(block).copied().unwrap_or(false)
    }

    /// The blocks whose last call unwinds into this one, directly or
    /// through the cleanup that follows.
    #[must_use]
    pub fn origins(&self, block: usize) -> &[usize] {
        self.origins.get(block).map_or(&[], Vec::as_slice)
    }

    /// Where the unwind of the call that ends a block goes.
    #[must_use]
    pub fn landing(&self, invoker: usize) -> Option<Landing> {
        self.landings.get(&invoker).copied()
    }

    /// The blocks that run when the unwind of the call that ends `invoker`
    /// is caught, which are the code of the handler.
    #[must_use]
    pub fn handler(&self, invoker: usize) -> &[usize] {
        self.handlers.get(&invoker).map_or(&[], Vec::as_slice)
    }

    /// Whether the block is the pad that ends the process when an unwind
    /// reaches it. It runs only after another panic, and what it calls is
    /// not a panic of the function's own.
    #[must_use]
    pub fn is_terminating(&self, block: usize) -> bool {
        self.terminating.get(block).copied().unwrap_or(false)
    }
}

/// Whether a block begins with a pad that filters, which is how an unwind
/// that must not leave the function is stopped.
fn terminates(block: &Block<'_>) -> bool {
    matches!(block.insts.first(), Some(Inst::Pad(pad)) if pad.filters)
}

/// The blocks reachable from `start` without unwinding.
///
/// The edges taken when a call unwinds are not followed. Those belong to
/// that call, and a block past one is guarded by it rather than by whatever
/// led to the block the call is in.
fn flood(edges: &[Vec<(usize, bool)>], start: usize) -> Vec<bool> {
    let mut seen = vec![false; edges.len()];
    let mut stack = vec![start];
    // A block is expanded only the first time it is seen, so the loop runs
    // at most once per block.
    while let Some(at) = stack.pop() {
        match seen.get_mut(at) {
            Some(flag) if !*flag => *flag = true,
            _ => continue,
        }
        for &(to, unwind) in edges.get(at).map_or(&[][..], Vec::as_slice) {
            if !unwind {
                stack.push(to);
            }
        }
    }
    seen
}

/// Works out what an unwind that enters `dest` does.
fn classify(
    blocks: &[Block<'_>],
    region: &[bool],
    dest: usize,
    aborts: &impl Fn(&str) -> bool,
) -> Landing {
    let mut resumes = false;
    let mut ends = false;
    for (block, _) in blocks.iter().zip(region).filter(|(_, inside)| **inside) {
        resumes |= block.end == End::Resume;
        for inst in &block.insts {
            match inst {
                Inst::Pad(pad) => ends |= pad.filters,
                Inst::Call(call) => {
                    if let super::module::Callee::Direct(name) = call.callee {
                        ends |= aborts(name);
                    }
                }
            }
        }
    }
    let catches = blocks.get(dest).is_some_and(|block| {
        matches!(block.insts.first(), Some(Inst::Pad(pad)) if pad.catches)
    });
    if resumes {
        Landing::Resumes
    } else if ends {
        Landing::Terminates
    } else if catches {
        Landing::Catches
    } else {
        Landing::Resumes
    }
}
