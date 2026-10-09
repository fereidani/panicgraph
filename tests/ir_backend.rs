//! What reading LLVM IR reports for crates that are really built.

mod support;

use std::{collections::BTreeMap, path::Path};

use crate::support::{
    analyse_json, findings, fixture, fixture_dir, run_on, run_on_with,
};

type Reported = BTreeMap<String, Vec<String>>;

/// The categories reported per function, with the IR read at a level.
fn at_level(dir: &Path, level: &str, extra: &[&str]) -> Reported {
    let mut args = vec!["--backend", "llvm", "--opt-level", level];
    args.extend_from_slice(extra);
    findings(&analyse_json(dir, "release", &args))
        .into_iter()
        .collect()
}

fn reaches(reported: &Reported, function: &str, category: &str) -> bool {
    reported
        .get(function)
        .is_some_and(|found| found.iter().any(|c| c == category))
}

#[test]
fn only_the_checks_the_optimizer_could_not_remove_are_reported() {
    let dir = fixture("inline");
    let optimized = at_level(&dir, "3", &[]);

    assert!(
        reaches(&optimized, "inline::must_open_caller", "index"),
        "any position may be passed, so the check stays: {optimized:?}"
    );
    assert!(
        reaches(&optimized, "inline::must_divide", "divide-by-zero"),
        "{optimized:?}"
    );
    assert!(
        !optimized.contains_key("inline::clean_guarded_caller"),
        "the optimizer folded the guarded index away: {optimized:?}"
    );
    assert!(
        !optimized.contains_key("inline::clean_checked_divide"),
        "{optimized:?}"
    );
}

#[test]
fn without_the_optimizer_every_check_is_there_as_written() {
    let dir = fixture("inline");
    let written = at_level(&dir, "0", &[]);

    for (function, category) in [
        ("inline::clean_guarded_caller", "index"),
        ("inline::clean_checked_divide", "divide-by-zero"),
        ("inline::must_open_caller", "index"),
        ("inline::must_divide", "divide-by-zero"),
    ] {
        assert!(
            reaches(&written, function, category),
            "{function} should reach {category}: {written:?}"
        );
    }
}

#[test]
fn an_inlined_helper_is_charged_to_the_caller_that_kept_its_check() {
    let dir = fixture("inline");
    let optimized = at_level(&dir, "3", &[]);

    // The helper is inlined into both callers and then folded against what
    // each passes, so the check lives on in one copy and not in the other.
    assert!(
        !reaches(&optimized, "inline::clean_guarded_caller", "index"),
        "{optimized:?}"
    );
    assert!(
        reaches(&optimized, "inline::must_open_caller", "index"),
        "{optimized:?}"
    );
}

#[test]
fn a_small_function_nothing_calls_is_still_read() {
    let dir = fixture("inline");
    for level in ["0", "3"] {
        let reported = at_level(&dir, level, &[]);
        assert!(
            reaches(&reported, "inline::must_unused_small", "index"),
            "at level {level}: {reported:?}"
        );
    }
}

#[test]
fn a_catch_that_was_inlined_still_contains_what_it_catches() {
    let dir = fixture("inline");
    for level in ["0", "3"] {
        let reported = at_level(&dir, level, &[]);
        assert!(
            !reaches(&reported, "inline::clean_caught", "explicit"),
            "the assertion unwinds only as far as the catch, at level \
             {level}: {reported:?}"
        );
    }
}

#[test]
fn a_count_overflow_is_found_in_reference_counting_that_was_inlined() {
    let dir = fixture("inline");
    for level in ["0", "3"] {
        let reported = at_level(&dir, level, &[]);
        assert!(
            reaches(&reported, "inline::must_clone_rc", "refcount-overflow"),
            "at level {level}: {reported:?}"
        );
    }
}

#[test]
fn the_report_says_what_it_was_read_from() {
    let output = run_on(
        &fixture("inline"),
        &["--backend", "llvm", "--opt-level", "3", "--suppress", ""],
    );
    let text = String::from_utf8_lossy(&output.stdout);
    for line in [
        "backend            llvm ir",
        "optimization       level 3",
        "debug info         lines",
    ] {
        assert!(text.contains(line), "missing `{line}` in:\n{text}");
    }
}

#[test]
fn the_json_report_records_the_backend_the_level_and_the_debug_information() {
    let report = analyse_json(
        &fixture("inline"),
        "release",
        &[
            "--backend",
            "llvm",
            "--opt-level",
            "2",
            "--debuginfo",
            "full",
        ],
    );
    let config = &report["config"];
    assert_eq!(config["backend"], "Llvm");
    assert_eq!(config["opt_level"], "2");
    assert_eq!(config["debuginfo"], "Full");
}

#[test]
fn why_follows_a_function_the_optimizer_inlined_to_the_check_that_remains() {
    let output = run_on(
        &fixture("inline"),
        &[
            "why",
            "must_open_caller",
            "--backend",
            "llvm",
            "--opt-level",
            "3",
            "--suppress",
            "",
        ],
    );
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("inline::must_open_caller"), "{text}");
    assert!(
        text.contains("inline::helper"),
        "the path goes through the helper that was inlined away: {text}"
    );
    assert!(
        text.contains("index out of bounds at src/lib.rs"),
        "the path ends at the check, in the source: {text}"
    );
}

#[test]
fn eliminated_lists_what_the_optimizer_removed_and_only_that() {
    let dir = fixture("inline");
    let output = run_on(
        &dir,
        &["eliminated", "--opt-level", "3", "--suppress", "", "--json"],
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|err| {
            panic!(
                "the report should be json: {err}\n{}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let functions = report["functions"].as_array().expect("a list");
    let removed = |name: &str| -> Vec<&str> {
        let Some(function) = functions.iter().find(|f| f["function"] == name)
        else {
            return Vec::new();
        };
        function["removed"]
            .as_array()
            .expect("a list")
            .iter()
            .filter_map(|r| r["category"].as_str())
            .collect()
    };

    assert_eq!(removed("inline::clean_guarded_caller"), ["index"]);
    assert_eq!(removed("inline::clean_checked_divide"), ["divide-by-zero"]);
    assert!(
        removed("inline::must_open_caller").is_empty(),
        "its check stays, so nothing was removed: {report}"
    );
    assert_eq!(report["as_written"]["opt_level"], "0");
    assert_eq!(report["optimized"]["opt_level"], "3");
}

#[test]
fn eliminated_does_not_count_a_body_becoming_readable_as_a_removed_panic() {
    let output = run_on(
        &fixture("inline"),
        &["eliminated", "--opt-level", "3", "--suppress", "", "--json"],
    );
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("json");
    let assumed = [
        "unknown",
        "foreign",
        "dyn-call",
        "fn-pointer",
        "generic-bound",
    ];
    for function in report["functions"].as_array().expect("a list") {
        for removed in function["removed"].as_array().expect("a list") {
            let category = removed["category"].as_str().expect("a name");
            assert!(
                !assumed.contains(&category),
                "{category} is not a panic: {function}"
            );
        }
    }
}

#[test]
fn eliminated_in_prose_names_the_function_the_category_and_the_place() {
    let output = run_on(
        &fixture("inline"),
        &["eliminated", "--opt-level", "3", "--suppress", ""],
    );
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.starts_with("Eliminated by the optimizer"), "{text}");
    assert!(text.contains("inline::clean_checked_divide"), "{text}");
    assert!(text.contains("divide-by-zero"), "{text}");
    assert!(text.contains("removed"), "{text}");
}

#[test]
fn eliminated_has_nothing_to_compare_an_unoptimized_build_with() {
    let output =
        run_on(&fixture("inline"), &["eliminated", "--opt-level", "0"]);
    assert_eq!(output.status.code(), Some(2));
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(text.contains("nothing to compare"), "{text}");
}

#[test]
fn what_the_optimizer_leaves_is_never_more_than_what_the_source_wrote() {
    let dir = fixture_dir();
    let written = at_level(&dir, "0", &["--all-crates"]);
    let optimized = at_level(&dir, "3", &["--all-crates"]);

    let invented: Vec<(&String, Vec<&String>)> = optimized
        .iter()
        .filter_map(|(function, categories)| {
            let before = written.get(function);
            let extra: Vec<&String> = categories
                .iter()
                .filter(|c| !before.is_some_and(|b| b.contains(c)))
                .collect();
            (!extra.is_empty()).then_some((function, extra))
        })
        .collect();
    assert!(
        invented.is_empty(),
        "the optimizer cannot add a panic: {invented:?}"
    );
    assert!(
        optimized.len() < written.len(),
        "{} functions panic optimized, {} as written",
        optimized.len(),
        written.len()
    );
}

#[test]
fn the_known_crate_is_told_apart_the_way_its_names_say() {
    let optimized = at_level(&fixture_dir(), "3", &[]);

    for (function, category) in [
        ("known::must_index", "index"),
        ("known::must_divide", "divide-by-zero"),
        ("known::must_unwrap", "unwrap"),
        ("known::must_rc_clone", "refcount-overflow"),
        ("known::must_rc_clone_through_helper", "refcount-overflow"),
    ] {
        assert!(
            reaches(&optimized, function, category),
            "{function} should reach {category}"
        );
    }
    for function in [
        "known::clean_divide_by_constant",
        "known::clean_fold",
        "known::clean_count_zeros",
        "known::must_not_catch_explicit",
    ] {
        assert!(
            !optimized.contains_key(function),
            "{function} should be clean: {:?}",
            optimized.get(function)
        );
    }
}

#[test]
fn a_panic_the_optimizer_proves_impossible_is_not_reported() {
    // A `u32` has ten digits at most, so the loop is unrolled and the read
    // one past the end of the buffer can never happen.
    let optimized = at_level(&fixture_dir(), "3", &[]);
    assert!(
        !optimized.contains_key("known::must_fill_past_the_end"),
        "{optimized:?}"
    );
    let written = at_level(&fixture_dir(), "0", &[]);
    assert!(reaches(&written, "known::must_fill_past_the_end", "index"));
}

#[test]
fn the_standard_library_built_from_source_is_read_through_the_wrapper() {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("std-ir");
    let output = run_on_with(
        &fixture_dir(),
        &[
            "--backend",
            "llvm",
            "--opt-level",
            "3",
            "--std",
            "full",
            "--profile",
            "release",
            "--suppress",
            "",
            "--json",
        ],
        &[("PANICGRAPH_CACHE", &cache)],
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|err| {
            panic!(
                "the report should be json: {err}\n{}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let reported: Reported = findings(&report).into_iter().collect();
    assert!(
        reaches(&reported, "known::must_push", "capacity-overflow"),
        "growing a vector reaches the funnel in the library: {reported:?}"
    );
    assert!(
        reaches(&reported, "known::must_deque_range", "index"),
        "{reported:?}"
    );
}
