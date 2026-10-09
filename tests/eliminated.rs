//! How the comparison of two builds is told, from graphs made by hand.

mod support;

use panicgraph::{
    Artifact, Backend, Category, Detail, EdgeKind, Graph, Policy, Solution,
    Solver,
    args::{self, Args},
    eliminated::{self, Side},
};

use crate::support::{BodyBuilder, artifact};

fn built(
    bodies: Vec<panicgraph::Body>,
    level: &str,
    debuginfo: Detail,
    rustc: &str,
) -> Graph {
    let mut made: Artifact = artifact(bodies);
    made.config.backend = Backend::Llvm;
    made.config.opt_level = Some(level.to_owned());
    made.config.debuginfo = Some(debuginfo);
    made.config.rustc = rustc.to_owned();
    Graph::from_artifacts(vec![made])
}

fn solved(graph: &Graph, args: &Args) -> Solution {
    Solver::new(
        graph,
        Policy {
            suppressed: args.suppress,
            edges: panicgraph::solve::Edges::default(),
        },
    )
    .solve()
    .expect("the solver should converge")
}

fn as_written() -> Vec<panicgraph::Body> {
    vec![
        BodyBuilder::new("kept").panics(Category::Index).build(),
        BodyBuilder::new("lost")
            .panics(Category::Index)
            .panics(Category::Explicit)
            .build(),
        BodyBuilder::new("gone").panics(Category::Index).build(),
        BodyBuilder::new("readable")
            .calls_unresolved(EdgeKind::FnPtr)
            .build(),
        BodyBuilder::new("exposed")
            .calls_unresolved(EdgeKind::Vtable)
            .build(),
    ]
}

fn optimized() -> Vec<panicgraph::Body> {
    vec![
        BodyBuilder::new("kept").panics(Category::Index).build(),
        BodyBuilder::new("lost").panics(Category::Index).build(),
        BodyBuilder::new("readable").build(),
        BodyBuilder::new("exposed").panics(Category::Index).build(),
        BodyBuilder::new("fresh").panics(Category::Unwrap).build(),
    ]
}

fn render(argv: &[&str], debuginfo: Detail, rustc: &str) -> String {
    let mut all = vec!["eliminated", "--suppress", ""];
    all.extend_from_slice(argv);
    let parsed = args::parse(all.iter().map(|s| (*s).to_owned()))
        .expect("the arguments are valid");
    let before = built(as_written(), "0", debuginfo, rustc);
    let after = built(optimized(), "3", debuginfo, rustc);
    let (before_solved, after_solved) =
        (solved(&before, &parsed), solved(&after, &parsed));
    let mut out = String::new();
    eliminated::render(
        Side {
            graph: &before,
            solution: &before_solved,
        },
        Side {
            graph: &after,
            solution: &after_solved,
        },
        &parsed,
        &mut out,
    )
    .expect("the comparison renders");
    out
}

const NIGHTLY: &str = "1.0.0-nightly (0000000 2000-01-01)";

#[test]
fn the_levels_compared_are_named_first() {
    let text = render(&[], Detail::Lines, NIGHTLY);
    assert!(text.starts_with("Eliminated by the optimizer"), "{text}");
    assert!(
        text.contains("optimization level 0, debug info lines"),
        "{text}"
    );
    assert!(
        text.contains("optimization level 3, debug info lines"),
        "{text}"
    );
}

#[test]
fn a_panic_that_is_gone_is_listed_and_one_that_stayed_is_kept_alongside() {
    let text = render(&[], Detail::Lines, NIGHTLY);
    let lost = text.split("\n\n").find(|part| part.starts_with("lost\n"));
    let lost = lost.expect("the function is listed");
    assert!(lost.contains("explicit"), "{lost}");
    assert!(lost.contains("removed"), "{lost}");
    assert!(lost.contains("index"), "{lost}");
    assert!(lost.contains("kept"), "{lost}");
    assert!(
        !text.split("\n\n").any(|part| part.starts_with("kept\n")),
        "a function that lost nothing is not listed: {text}"
    );
}

#[test]
fn a_function_with_no_code_left_lost_its_panics_when_the_build_can_say_so() {
    let text = render(&[], Detail::Lines, NIGHTLY);
    assert!(text.contains("removed with the function"), "{text}");
}

#[test]
fn without_debug_information_a_missing_function_may_have_been_inlined() {
    let text = render(&[], Detail::None, NIGHTLY);
    assert!(text.contains("inlined away"), "{text}");
    assert!(!text.contains("removed with the function"), "{text}");
}

#[test]
fn a_compiler_that_cannot_keep_small_functions_makes_a_missing_one_unclear() {
    let text = render(&[], Detail::Lines, "1.0.0 (0000000 2000-01-01)");
    assert!(text.contains("not a nightly"), "{text}");
    assert!(!text.contains("removed with the function"), "{text}");
}

#[test]
fn a_body_that_became_readable_is_not_a_panic_the_optimizer_removed() {
    let text = render(&[], Detail::Lines, NIGHTLY);
    assert!(
        !text
            .split("\n\n")
            .any(|part| part.starts_with("readable\n")),
        "{text}"
    );
    assert!(
        !text.contains("fn-pointer"),
        "unreadable code is not a panic: {text}"
    );
    assert!(text.contains("could not be read as written"), "{text}");
}

#[test]
fn a_panic_that_appeared_says_whether_the_baseline_had_seen_all_of_it() {
    let text = render(&[], Detail::Lines, NIGHTLY);
    let exposed = text
        .split("\n\n")
        .find(|part| part.starts_with("exposed\n"))
        .expect("the function is listed");
    assert!(exposed.contains("now readable"), "{exposed}");
    let fresh = text
        .split("\n\n")
        .find(|part| part.starts_with("fresh\n"))
        .expect("the function is listed");
    assert!(fresh.contains("only in the optimized build"), "{fresh}");
}

#[test]
fn the_json_comparison_carries_the_same_facts() {
    let text = render(&["--json"], Detail::Lines, NIGHTLY);
    let report: serde_json::Value =
        serde_json::from_str(&text).expect("the comparison is json");
    assert_eq!(report["as_written"]["opt_level"], "0");
    assert_eq!(report["optimized"]["opt_level"], "3");
    let functions = report["functions"].as_array().expect("a list");
    let names: Vec<&str> = functions
        .iter()
        .map(|f| f["function"].as_str().expect("a name"))
        .collect();
    assert_eq!(names, ["gone", "lost"], "listed by name: {report}");
    assert_eq!(functions[0]["absence"], "removed");
    assert_eq!(functions[1]["removed"][0]["category"], "explicit");
    assert_eq!(functions[1]["kept"][0], "index");
    assert_eq!(functions[1]["absence"], "present");
    let appeared = report["appeared"].as_array().expect("a list");
    let unread: Vec<(&str, bool)> = appeared
        .iter()
        .map(|a| {
            (
                a["function"].as_str().expect("a name"),
                a["unread"].as_bool().expect("a flag"),
            )
        })
        .collect();
    assert_eq!(unread, [("exposed", true), ("fresh", false)]);
}

#[test]
fn an_optimizer_that_removed_nothing_says_so() {
    let args = args::parse(["eliminated", "--suppress", ""].map(str::to_owned))
        .expect("valid");
    let same = || {
        built(
            vec![BodyBuilder::new("kept").panics(Category::Index).build()],
            "3",
            Detail::Lines,
            NIGHTLY,
        )
    };
    let (before, after) = (same(), same());
    let (before_solved, after_solved) =
        (solved(&before, &args), solved(&after, &args));
    let mut out = String::new();
    eliminated::render(
        Side {
            graph: &before,
            solution: &before_solved,
        },
        Side {
            graph: &after,
            solution: &after_solved,
        },
        &args,
        &mut out,
    )
    .expect("renders");
    assert!(out.contains("removed no panic"), "{out}");
}
