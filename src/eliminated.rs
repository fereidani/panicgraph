//! What the optimizer took out.
//!
//! The same crate is built twice, once with no optimization and once at the
//! level asked about, and the panics of each build are solved under the same
//! policy. A panic the first has and the second lacks is one the optimizer
//! proved could not happen, or removed along with the code around it. Both
//! builds are named by symbols that do not depend on the level, so a
//! function is the same function in both.

use std::fmt::Write as _;

use anyhow::Result;

use crate::{
    CategorySet, Detail, Graph, Solution,
    args::{Args, Format},
    report::{self, Finding},
    util::{Map, Set},
};

/// One build of the comparison, solved.
#[derive(Clone, Copy)]
pub struct Side<'a> {
    /// The functions of the build.
    pub graph: &'a Graph,
    /// What each can raise.
    pub solution: &'a Solution,
}

/// What became of the panics of one function.
struct Change<'a> {
    finding: &'a Finding<'a>,
    removed: CategorySet,
    kept: CategorySet,
    /// The categories that stand for unreadable code, and that the function
    /// reached as written and no longer does. A body that became readable is
    /// a change in what the analysis can see, not in what the program does,
    /// so these are never counted as panics the optimizer removed.
    readable: CategorySet,
    /// Whether the function has no body at all in the optimized build.
    absent: bool,
}

/// Writes which panics the optimizer removed.
///
/// # Errors
///
/// Returns an error if JSON serialisation fails.
pub fn render(
    baseline: Side<'_>,
    optimized: Side<'_>,
    args: &Args,
    out: &mut String,
) -> Result<()> {
    let before = report::collect(baseline.graph, baseline.solution, args);
    let after = report::collect(optimized.graph, optimized.solution, args);
    let changes = compare(&before, &after, optimized.graph, args);
    let added = appeared(&before, &after);
    let panicking = before
        .iter()
        .filter(|f| !f.categories.difference(CategorySet::assumed()).is_empty())
        .count();
    match args.format {
        Format::Json => json(baseline, optimized, &changes, &added, args, out)?,
        _ => human(baseline, optimized, &changes, &added, panicking, out),
    }
    Ok(())
}

/// Works out, for every function that could panic as written, which of its
/// panics are still there.
fn compare<'a>(
    before: &'a [Finding<'a>],
    after: &[Finding<'_>],
    optimized: &Graph,
    args: &Args,
) -> Vec<Change<'a>> {
    let now: Map<(&str, &str), CategorySet> = after
        .iter()
        .map(|f| ((f.krate, f.name), f.categories))
        .collect();
    let selection = args.selection();
    let present: Set<(&str, &str)> = optimized
        .iter()
        .filter(|(_, body)| !body.opaque)
        .map(|(_, body)| (body.krate.as_str(), selection.name(body)))
        .collect();
    let assumed = CategorySet::assumed();
    before
        .iter()
        .map(|finding| {
            let key = (finding.krate, finding.name);
            let kept = now.get(&key).copied().unwrap_or(CategorySet::EMPTY);
            let lost = finding.categories.difference(kept);
            Change {
                finding,
                removed: lost.difference(assumed),
                kept: finding.categories.intersection(kept).difference(assumed),
                readable: lost.intersection(assumed),
                absent: !present.contains(&key),
            }
        })
        .collect()
}

/// The functions that panic in the optimized build and did not as written,
/// with what they panic with, and whether the as-written build had left
/// part of the function unread.
fn appeared<'a>(
    before: &[Finding<'_>],
    after: &'a [Finding<'a>],
) -> Vec<Appeared<'a>> {
    let was: Map<(&str, &str), CategorySet> = before
        .iter()
        .map(|f| ((f.krate, f.name), f.categories))
        .collect();
    after
        .iter()
        .filter_map(|finding| {
            let held = was
                .get(&(finding.krate, finding.name))
                .copied()
                .unwrap_or(CategorySet::EMPTY);
            let new = finding
                .categories
                .difference(held)
                .difference(CategorySet::assumed());
            (!new.is_empty()).then_some(Appeared {
                finding,
                categories: new,
                unread: !held.intersection(CategorySet::assumed()).is_empty(),
            })
        })
        .collect()
}

/// A function that panics in the optimized build and did not as written.
struct Appeared<'a> {
    finding: &'a Finding<'a>,
    categories: CategorySet,
    /// The as-written build could not read all of the function, so the
    /// panic may have been there all along.
    unread: bool,
}

impl Appeared<'_> {
    const fn explanation(&self) -> &'static str {
        if self.unread {
            "now readable; the as-written build could not see into all of it"
        } else {
            "only in the optimized build"
        }
    }
}

fn describe(side: Side<'_>) -> String {
    let Some(config) = side.graph.config() else {
        return "unknown build".to_owned();
    };
    let level = config.opt_level.as_deref().unwrap_or("unknown");
    let detail = config.debuginfo.unwrap_or(Detail::None);
    format!("optimization level {level}, debug info {}", detail.name())
}

/// What it means that a function has no body in the optimized build.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Absence {
    /// It has one.
    Present,
    /// It was inlined into its callers, and without debug information
    /// nothing says which of its panics lived on there.
    Inlined,
    /// Nothing of it survived, and the build can show that.
    Removed,
    /// There is no code for it, which a compiler that cannot be asked to
    /// keep small functions does also for one nothing calls.
    Unclear,
}

impl Absence {
    fn of(change: &Change<'_>, optimized: Side<'_>) -> Self {
        if !change.absent {
            return Self::Present;
        }
        let config = optimized.graph.config();
        let traced = config
            .and_then(|config| config.debuginfo)
            .is_some_and(|detail| detail != Detail::None);
        let complete = config.is_some_and(|config| {
            config.rustc.contains("nightly") || config.rustc.contains("-dev")
        });
        if !traced {
            Self::Inlined
        } else if complete {
            Self::Removed
        } else {
            Self::Unclear
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Present => "present",
            Self::Inlined => "inlined",
            Self::Removed => "removed",
            Self::Unclear => "unclear",
        }
    }

    const fn verdict(self) -> &'static str {
        match self {
            Self::Present => "removed",
            Self::Inlined => {
                "gone from the build; inlined away, so it may live on in \
                 its callers (build with debug info to tell)"
            }
            Self::Removed => "removed with the function",
            Self::Unclear => {
                "gone from the build; a compiler that is not a nightly also \
                 leaves out a small function nothing calls, so this does \
                 not show the optimizer removed it"
            }
        }
    }
}

fn human(
    baseline: Side<'_>,
    optimized: Side<'_>,
    changes: &[Change<'_>],
    added: &[Appeared<'_>],
    total: usize,
    out: &mut String,
) {
    let touched: Vec<&Change<'_>> = changes
        .iter()
        .filter(|change| !change.removed.is_empty())
        .collect();
    out.push_str("Eliminated by the optimizer\n");
    let _ = writeln!(out, "    as written          {}", describe(baseline));
    let _ = writeln!(out, "    optimized           {}", describe(optimized));
    let _ = writeln!(
        out,
        "    functions           {total} can panic as written, {} lost \
         panics",
        touched.len()
    );
    if touched.is_empty() && added.is_empty() {
        out.push_str("\nThe optimizer removed no panic under this policy.\n");
        return;
    }
    out.push('\n');
    for change in touched {
        function_prose(baseline, optimized, change, out);
    }
    for item in added {
        let _ = writeln!(out, "{}", item.finding.name);
        let _ = writeln!(
            out,
            "    {:<18} appeared: {}",
            item.categories.names().join(", "),
            item.explanation()
        );
        out.push('\n');
    }
    let unread = changes
        .iter()
        .filter(|change| !change.readable.is_empty())
        .count();
    if unread > 0 {
        let noun = if unread == 1 { "function" } else { "functions" };
        let _ = writeln!(
            out,
            "{unread} {noun} also stopped reaching code that could not be \
             read as written. That is the analysis seeing more, not the \
             optimizer removing a panic, and is not counted above."
        );
    }
}

fn function_prose(
    baseline: Side<'_>,
    optimized: Side<'_>,
    change: &Change<'_>,
    out: &mut String,
) {
    let absence = Absence::of(change, optimized);
    let finding = change.finding;
    let _ = writeln!(out, "{}", finding.name);
    if let Some(loc) = finding
        .ids
        .first()
        .and_then(|&id| baseline.graph.body(id).loc.as_ref())
    {
        let _ = writeln!(out, "    defined at {loc}");
    }
    for category in change.removed.iter() {
        let how = site_of(baseline, finding, category);
        let verdict = absence.verdict();
        let _ = writeln!(out, "    {category:<18} {verdict}{how}");
    }
    for category in change.kept.iter() {
        let _ = writeln!(out, "    {category:<18} kept");
    }
    out.push('\n');
}

/// Where the panic was written in the build that still had it.
fn site_of(
    baseline: Side<'_>,
    finding: &Finding<'_>,
    category: crate::Category,
) -> String {
    match report::direct_site(
        baseline.graph,
        baseline.solution,
        finding,
        category,
    ) {
        Some((reason, Some(loc))) => format!(" ({reason} at {loc})"),
        Some((reason, None)) => format!(" ({reason})"),
        None => " (reached through a call)".to_owned(),
    }
}

fn json(
    baseline: Side<'_>,
    optimized: Side<'_>,
    changes: &[Change<'_>],
    added: &[Appeared<'_>],
    args: &Args,
    out: &mut String,
) -> Result<()> {
    let functions: Vec<serde_json::Value> = changes
        .iter()
        .filter(|change| !change.removed.is_empty())
        .map(|change| {
            let removed: Vec<serde_json::Value> = change
                .removed
                .iter()
                .map(|category| {
                    let site = report::direct_site(
                        baseline.graph,
                        baseline.solution,
                        change.finding,
                        category,
                    );
                    serde_json::json!({
                        "category": category.name(),
                        "reason": site.as_ref().map(|(reason, _)| *reason),
                        "location": site.and_then(|(_, loc)| loc),
                    })
                })
                .collect();
            let body = change
                .finding
                .ids
                .first()
                .map(|&id| baseline.graph.body(id));
            serde_json::json!({
                "function": change.finding.name,
                "crate": change.finding.krate,
                "location": body
                    .and_then(|body| body.loc.as_ref())
                    .map(ToString::to_string),
                "removed": removed,
                "kept": change.kept.names(),
                "readable": change.readable.names(),
                "absence": Absence::of(change, optimized).name(),
            })
        })
        .collect();
    let appeared: Vec<serde_json::Value> = added
        .iter()
        .map(|item| {
            serde_json::json!({
                "function": item.finding.name,
                "crate": item.finding.krate,
                "categories": item.categories.names(),
                "unread": item.unread,
            })
        })
        .collect();
    let doc = serde_json::json!({
        "as_written": baseline.graph.config(),
        "optimized": optimized.graph.config(),
        "suppressed": args.suppress.names(),
        "functions": functions,
        "appeared": appeared,
    });
    out.push_str(&serde_json::to_string_pretty(&doc)?);
    out.push('\n');
    Ok(())
}
