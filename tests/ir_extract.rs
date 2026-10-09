//! What the extractor makes of a module, from IR written to show one thing.

mod support;

use panicgraph::{
    Body, Category, EdgeKind, Graph, Guard, PanicSite, Policy, Solver,
    Termination, UnwindOrigin,
    ir::{Options, extract},
};

use crate::support::artifact;

const IDX: &str = "_ZN5probe3idx17h0123456789abcdefE";
const LOG: &str = "_ZN5probe3log17h0123456789abcdefE";
const DROP: &str = "_ZN5probe4drop17h0123456789abcdefE";
const WORK: &str = "_ZN5probe4work17h0123456789abcdefE";
const BOUNDS: &str =
    "_ZN4core9panicking18panic_bounds_check17h0123456789abcdefE";
const PANIC: &str = "_ZN4core9panicking5panic17h0123456789abcdefE";
const PANIC_FMT: &str = "_ZN4core9panicking9panic_fmt17h0123456789abcdefE";
const IN_CLEANUP: &str =
    "_ZN4core9panicking16panic_in_cleanup17h0123456789abcdefE";
const RESULT_UNWRAP: &str =
    "_ZN4core6result13unwrap_failed17h0123456789abcdefE";
const POISON_FMT: &str =
    "_ZN3std4sync6poison20PoisonError$LT$T$GT$3fmt17h0123456789abcdefE";
const CAPACITY: &str =
    "_ZN5alloc7raw_vec17capacity_overflow17h0123456789abcdefE";
const INC_STRONG: &str =
    "_ZN5alloc3rcs2rc13Rc$LT$u32$GT$10inc_strong17h0123456789abcdefE";

/// The place `src/lib.rs:2:5`, and the file it names.
const PLACE: &str = r#"
@file = private unnamed_addr constant [11 x i8] c"src/lib.rs\00", align 1
@loc = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @file, [16 x i8] c"\0A\00\00\00\00\00\00\00\02\00\00\00\05\00\00\00" }>, align 8
attributes #0 = { nounwind }
attributes #1 = { noreturn }
"#;

fn bodies(text: &str) -> Vec<Body> {
    extract(
        Options {
            krate: "probe".to_owned(),
            primary: true,
        },
        &[text],
    )
}

fn named<'a>(bodies: &'a [Body], display: &str) -> &'a Body {
    bodies
        .iter()
        .find(|body| body.display == display)
        .unwrap_or_else(|| panic!("no body named {display}"))
}

fn module(parts: &[&str]) -> String {
    let mut out = String::from(PLACE);
    for part in parts {
        out.push_str(part);
        out.push('\n');
    }
    out
}

fn function(name: &str, attrs: &str, body: &str) -> String {
    format!(
        "define void @{name}(ptr %p, i64 %n, i64 %i) unnamed_addr {attrs} \
         personality ptr @rust_eh_personality {{\nstart:\n{body}\n}}\n"
    )
}

#[test]
fn a_bounds_check_that_survived_is_an_index_panic_where_it_was_written() {
    let text = module(&[&function(
        IDX,
        "",
        &format!(
            "  br i1 undef, label %ok, label %panic\nok:\n  ret void\npanic:\n  call void @{BOUNDS}(i64 %i, i64 %n, ptr @loc) #1\n  unreachable"
        ),
    )]);
    let bodies = bodies(&text);
    let idx = named(&bodies, "probe::idx");
    assert!(idx.local && !idx.opaque);
    let [site] = idx.sites.as_slice() else {
        panic!("one site, got {:?}", idx.sites);
    };
    assert_eq!(site.category, Category::Index);
    assert_eq!(site.termination, Termination::Unwind);
    assert_eq!(site.reason, "index out of bounds");
    assert_eq!(
        site.loc.as_ref().map(ToString::to_string).as_deref(),
        Some("src/lib.rs:2:5"),
        "without debug information the place is the constant the call is handed"
    );
    assert_eq!(site.guard, Guard::always());
}

#[test]
fn a_message_passed_as_a_string_and_a_length_is_the_reason() {
    let text = format!(
        "@msg = private unnamed_addr constant [4 x i8] c\"boom\", align 1\n{}",
        module(&[&function(
            IDX,
            "",
            &format!(
                "  call void @{PANIC}(ptr @msg, i64 4, ptr @loc) #1\n  unreachable"
            ),
        )])
    );
    let bodies = bodies(&text);
    let [site] = named(&bodies, "probe::idx").sites.as_slice() else {
        panic!("one site");
    };
    assert_eq!(site.category, Category::Explicit);
    assert_eq!(site.reason, "panics with \"boom\"");
}

#[test]
fn a_message_folded_into_a_format_template_is_read_through_its_tagged_length() {
    let text = format!(
        "@msg = private unnamed_addr constant [6 x i8] c\"boom 1\", align 1\n{}",
        module(&[&function(
            IDX,
            "",
            &format!(
                "  call void @{PANIC_FMT}(ptr @msg, ptr inttoptr (i64 13 to ptr), ptr @loc) #1\n  unreachable"
            ),
        )])
    );
    let bodies = bodies(&text);
    let [site] = named(&bodies, "probe::idx").sites.as_slice() else {
        panic!("one site");
    };
    assert_eq!(site.reason, "panics with \"boom 1\"");
}

#[test]
fn a_template_with_holes_in_it_is_not_taken_for_a_message() {
    // The first byte is a tag, not text.
    let text = format!(
        "@msg = private unnamed_addr constant [4 x i8] c\"\\01ab\\00\", align 1\n{}",
        module(&[&function(
            IDX,
            "",
            &format!(
                "  call void @{PANIC_FMT}(ptr @msg, ptr %p, ptr @loc) #1\n  unreachable"
            ),
        )])
    );
    let bodies = bodies(&text);
    let [site] = named(&bodies, "probe::idx").sites.as_slice() else {
        panic!("one site");
    };
    assert_eq!(site.reason, "calls core::panicking::panic_fmt");
}

#[test]
fn a_call_in_a_cleanup_runs_only_while_the_call_that_unwinds_into_it_does() {
    let text = module(&[&function(
        WORK,
        "",
        &format!(
            "  invoke void @{LOG}(i64 1)\n          to label %next unwind label %cleanup\nnext:\n  ret void\ncleanup:\n  %e = landingpad {{ ptr, i32 }}\n          cleanup\n  call void @{DROP}(ptr %p)\n  resume {{ ptr, i32 }} %e"
        ),
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    let calls: Vec<(&str, &Guard)> = work
        .calls
        .iter()
        .map(|call| (call.callee_display.as_str(), &call.guard))
        .collect();
    assert_eq!(calls.len(), 2, "{calls:?}");
    assert_eq!(calls[0], ("probe::log", &Guard::always()));
    assert_eq!(
        calls[1],
        (
            "probe::drop",
            &Guard {
                normal: false,
                origins: vec![UnwindOrigin::Call(0)]
            }
        )
    );
}

#[test]
fn a_panic_that_unwinds_into_a_cleanup_is_what_the_cleanup_waits_on() {
    let text = module(&[&function(
        WORK,
        "",
        &format!(
            "  invoke void @{PANIC_FMT}(ptr %p, ptr %p, ptr @loc) #1\n          to label %never unwind label %cleanup\nnever:\n  unreachable\ncleanup:\n  %e = landingpad {{ ptr, i32 }}\n          cleanup\n  call void @{DROP}(ptr %p)\n  resume {{ ptr, i32 }} %e"
        ),
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    assert_eq!(work.sites.len(), 1);
    assert_eq!(
        work.calls[0].guard,
        Guard {
            normal: false,
            origins: vec![UnwindOrigin::Site(0)]
        }
    );
}

#[test]
fn a_plain_call_in_a_function_that_cannot_unwind_aborts_instead() {
    let text = module(&[&function(
        IDX,
        "#0",
        &format!(
            "  call void @{BOUNDS}(i64 %i, i64 %n, ptr @loc) #1\n  unreachable"
        ),
    )]);
    let bodies = bodies(&text);
    let [site] = named(&bodies, "probe::idx").sites.as_slice() else {
        panic!("one site");
    };
    assert!(site.terminates, "the unwind has nowhere to go");
}

#[test]
fn a_pad_that_ends_the_process_makes_the_call_abort_and_is_not_itself_a_panic()
{
    let text = module(&[&function(
        WORK,
        "",
        &format!(
            "  invoke void @{LOG}(i64 1)\n          to label %ok unwind label %terminate\nok:\n  ret void\nterminate:\n  %t = landingpad {{ ptr, i32 }}\n          filter [0 x ptr] zeroinitializer\n  call void @{IN_CLEANUP}() #1\n  unreachable"
        ),
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    assert!(work.sites.is_empty(), "{:?}", work.sites);
    assert_eq!(work.calls.len(), 1);
    assert!(work.calls[0].terminates);
    assert!(!work.calls[0].barrier);
}

#[test]
fn a_pad_that_catches_stops_the_unwind_of_the_call_that_enters_it() {
    let text = module(&[&function(
        WORK,
        "",
        &format!(
            "  invoke void @{LOG}(i64 1)\n          to label %ok unwind label %catch\nok:\n  ret void\ncatch:\n  %c = landingpad {{ ptr, i32 }}\n          catch ptr null\n  ret void"
        ),
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    assert!(work.calls[0].barrier);
    assert!(!work.calls[0].terminates);
}

#[test]
fn a_panic_raised_inside_a_catch_is_contained_but_still_wakes_the_handler() {
    let text = module(&[&function(
        WORK,
        "",
        &format!(
            "  invoke void @{PANIC_FMT}(ptr %p, ptr %p, ptr @loc) #1\n          to label %never unwind label %catch\nnever:\n  unreachable\ncatch:\n  %c = landingpad {{ ptr, i32 }}\n          catch ptr null\n  call void @{DROP}(ptr %p)\n  ret void"
        ),
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    let [site] = work.sites.as_slice() else {
        panic!("one site");
    };
    assert!(site.contained, "the panic does not leave the function");
    assert_eq!(
        work.calls[0].guard.origins,
        [UnwindOrigin::Site(0)],
        "the handler runs because it unwound"
    );
    let graph = Graph::from_artifacts(vec![artifact(bodies)]);
    let solution = Solver::new(&graph, Policy::default()).solve().unwrap();
    let id = graph
        .find_by_display("probe::work")
        .into_iter()
        .next()
        .unwrap();
    assert!(
        !solution.enabled(id).contains(Category::Explicit),
        "a contained panic is not the function's"
    );
}

#[test]
fn runtime_shims_and_memory_functions_raise_nothing() {
    let text = module(&[&function(
        WORK,
        "",
        "  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 8, i1 false)\n  %a = call ptr @__rust_alloc(i64 8, i64 8)\n  call void @memcpy(ptr %p, ptr %p, i64 8)\n  ret void",
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    assert!(work.sites.is_empty() && work.calls.is_empty());
}

#[test]
fn a_call_into_c_is_foreign_code_with_no_body_to_read() {
    let text = module(&[&function(
        WORK,
        "",
        "  %t = call i32 @isatty(i32 1)\n  ret void",
    )]);
    let bodies = bodies(&text);
    let work = named(&bodies, "probe::work");
    assert_eq!(work.calls[0].callee_display, "isatty");
    assert_eq!(work.calls[0].kind, EdgeKind::Static);
    let stub = named(&bodies, "isatty");
    assert!(stub.opaque && stub.foreign && !stub.local);
}

#[test]
fn a_call_through_a_pointer_or_a_vtable_is_unresolved_by_kind() {
    let text = module(&[&function(
        WORK,
        "",
        "  %m = load ptr, ptr %p, align 8, !invariant.load !1\n  call void %m(ptr %p)\n  call void %p(ptr %p)\n  ret void",
    )]);
    let bodies = bodies(&text);
    let kinds: Vec<EdgeKind> = named(&bodies, "probe::work")
        .calls
        .iter()
        .map(|call| call.kind)
        .collect();
    assert_eq!(kinds, [EdgeKind::Vtable, EdgeKind::FnPtr]);
}

#[test]
fn an_unwrap_of_a_poisoned_lock_is_told_by_the_type_its_error_table_names() {
    let text = format!(
        "@msg = private unnamed_addr constant [4 x i8] c\"oops\", align 1\n@table = private unnamed_addr constant <{{ ptr, [16 x i8], ptr }}> <{{ ptr null, [16 x i8] zeroinitializer, ptr @{POISON_FMT} }}>, align 8\n{}",
        module(&[&function(
            IDX,
            "",
            &format!(
                "  call void @{RESULT_UNWRAP}(ptr @msg, i64 4, ptr %p, ptr @table, ptr @loc) #1\n  unreachable"
            ),
        )])
    );
    let bodies = bodies(&text);
    let [site] = named(&bodies, "probe::idx").sites.as_slice() else {
        panic!("one site");
    };
    assert_eq!(site.category, Category::Poison);
}

#[test]
fn a_collection_growth_funnel_by_name_is_the_panic_it_stands_for() {
    let text = module(&[&function(
        WORK,
        "",
        &format!("  call void @{CAPACITY}() #1\n  unreachable"),
    )]);
    let bodies = bodies(&text);
    let [site] = named(&bodies, "probe::work").sites.as_slice() else {
        panic!("one site");
    };
    assert_eq!(site.category, Category::CapacityOverflow);
}

#[test]
fn a_trap_in_reference_counting_code_is_a_count_overflow_and_any_other_is_not()
{
    let text = format!(
        "{}\n!1 = !DIFile(filename: \"rc.rs\", directory: \"\")\n!2 = distinct !DISubprogram(name: \"inc_strong<u32>\", linkageName: \"{INC_STRONG}\", file: !1, line: 3)\n!3 = !DILocation(line: 4, column: 9, scope: !2)\n!4 = distinct !DISubprogram(name: \"other\", linkageName: \"{WORK}\", file: !1, line: 9)\n!5 = !DILocation(line: 10, column: 5, scope: !4)\n",
        module(&[
            &format!(
                "define void @{INC_STRONG}(ptr %p) !dbg !2 {{\nstart:\n  call void @llvm.trap(), !dbg !3\n  unreachable\n}}"
            ),
            &format!(
                "define void @{WORK}(ptr %p) !dbg !4 {{\nstart:\n  call void @llvm.trap(), !dbg !5\n  unreachable\n}}"
            ),
        ])
    );
    let bodies = bodies(&text);
    let counted = bodies
        .iter()
        .find(|body| body.display.contains("inc_strong"))
        .expect("the counting function is read");
    let [site] = counted.sites.as_slice() else {
        panic!("one site, got {:?}", counted.sites);
    };
    assert_eq!(site.category, Category::RefCountOverflow);
    assert_eq!(site.termination, Termination::Abort);
    assert_eq!(named(&bodies, "probe::work").sites.len(), 0);
}

#[test]
fn two_copies_of_a_function_in_two_modules_are_one_body() {
    let first = module(&[&function(
        WORK,
        "",
        &format!("  call void @{LOG}(i64 1)\n  ret void"),
    )]);
    let second = module(&[&function(
        WORK,
        "",
        &format!(
            "  call void @{LOG}(i64 1)\n  call void @{DROP}(ptr %p)\n  ret void"
        ),
    )]);
    let bodies = extract(
        Options {
            krate: "probe".to_owned(),
            primary: true,
        },
        &[&first, &second],
    );
    let work = bodies.iter().filter(|b| b.display == "probe::work").count();
    assert_eq!(work, 1);
    assert_eq!(named(&bodies, "probe::work").calls.len(), 2);
}

#[test]
fn a_call_to_an_alias_is_a_call_to_what_it_is_an_alias_of() {
    let text = format!(
        "@{ALIAS} = internal unnamed_addr alias void (i64), ptr @{LOG}\n{}",
        module(&[&function(
            WORK,
            "",
            &format!("  call void @{ALIAS}(i64 1)\n  ret void"),
        )])
    );
    let bodies = bodies(&text);
    assert_eq!(
        named(&bodies, "probe::work").calls[0]
            .callee
            .as_ref()
            .map(|key| key.0.as_str()),
        Some(LOG)
    );
    assert!(bodies.iter().any(|body| body.key.0 == ALIAS));
}

#[test]
fn an_exported_function_of_the_crate_is_the_crates_own() {
    let text = module(&[&function(
        "exported_index",
        "",
        &format!(
            "  call void @{BOUNDS}(i64 %i, i64 %n, ptr @loc) #1\n  unreachable"
        ),
    )]);
    let bodies = bodies(&text);
    let exported = named(&bodies, "exported_index");
    assert!(
        exported.local,
        "a symbol the compiler did not mangle, defined here, is ours"
    );
    assert_eq!(exported.krate, "probe");
}

#[test]
fn the_entry_point_the_compiler_writes_around_main_is_not_the_crates_code() {
    let text = module(&[&function(
        "main",
        "",
        &format!("  call void @{LOG}(i64 1)\n  ret void"),
    )]);
    let bodies = bodies(&text);
    assert!(!named(&bodies, "main").local);
}

const ALIAS: &str = "_ZN5probe5alias17h0123456789abcdefE";

/// Two functions that inline the same helper, in one of which the check on
/// its index was folded away and in the other kept.
const INLINED: &str = r#"
!1 = !DIFile(filename: "src/lib.rs", directory: "/w")
!10 = distinct !DISubprogram(name: "a", linkageName: "_ZN5probe1a17h0123456789abcdefE", file: !1, line: 10)
!11 = distinct !DISubprogram(name: "helper", linkageName: "_ZN5probe6helper17h0123456789abcdefE", file: !1, line: 5)
!12 = distinct !DISubprogram(name: "b", linkageName: "_ZN5probe1b17h0123456789abcdefE", file: !1, line: 20)
!20 = !DILocation(line: 6, column: 5, scope: !11, inlinedAt: !21)
!21 = distinct !DILocation(line: 11, column: 9, scope: !10)
!30 = !DILocation(line: 6, column: 5, scope: !11, inlinedAt: !32)
!31 = !DILocation(line: 7, column: 5, scope: !11, inlinedAt: !32)
!32 = distinct !DILocation(line: 21, column: 5, scope: !12)
define void @_ZN5probe3log17h0123456789abcdefE(i64 %x) unnamed_addr {
start:
  ret void
}
define void @_ZN5probe1a17h0123456789abcdefE(ptr %v.0, i64 %v.1) unnamed_addr !dbg !10 {
start:
  call void @_ZN5probe3log17h0123456789abcdefE(i64 3), !dbg !20
  ret void
}
define void @_ZN5probe1b17h0123456789abcdefE(ptr %v.0, i64 %v.1, i64 %i) unnamed_addr !dbg !12 {
start:
  call void @_ZN5probe3log17h0123456789abcdefE(i64 %i), !dbg !30
  br i1 undef, label %ok, label %panic
ok:
  ret void
panic:
  call void @_ZN4core9panicking18panic_bounds_check17h0123456789abcdefE(i64 %i, i64 %v.1, ptr @loc) #1, !dbg !31
  unreachable
}
"#;

fn inlined() -> Vec<Body> {
    bodies(&format!("{PLACE}{INLINED}"))
}

#[test]
fn a_function_that_was_inlined_is_rebuilt_where_the_calls_inside_it_survive() {
    let bodies = inlined();
    let a = named(&bodies, "probe::a");
    let [edge] = a.calls.as_slice() else {
        panic!("a calls its inlined helper: {:?}", a.calls);
    };
    assert_eq!(edge.callee_display, "probe::helper");
    assert_eq!(
        edge.loc.as_ref().map(ToString::to_string).as_deref(),
        Some("src/lib.rs:11:9"),
        "the edge is at the place the helper was inlined"
    );
}

#[test]
fn each_copy_of_an_inlined_function_belongs_to_the_function_it_landed_in() {
    let bodies = inlined();
    let copies: Vec<&Body> = bodies
        .iter()
        .filter(|body| body.display == "probe::helper")
        .collect();
    assert_eq!(copies.len(), 2, "one for each function it was inlined into");
    assert_ne!(copies[0].key, copies[1].key);
    for copy in &copies {
        assert!(copy.local, "locality comes from the symbol, not the key");
        assert!(!copy.key.is_open());
    }
    let sites: Vec<usize> = copies.iter().map(|c| c.sites.len()).collect();
    assert_eq!(
        sites.iter().sum::<usize>(),
        1,
        "only b's copy kept the check"
    );
}

#[test]
fn a_caller_does_not_inherit_the_panics_another_caller_kept_of_an_inlined_function()
 {
    let graph = Graph::from_artifacts(vec![artifact(inlined())]);
    let solution = Solver::new(&graph, Policy::default()).solve().unwrap();
    let of = |name: &str| {
        let id = graph.find_by_display(name)[0];
        solution.enabled(id)
    };
    assert!(
        of("probe::a").is_empty(),
        "a folded the check away; it must not be charged with b's"
    );
    assert!(of("probe::b").contains(Category::Index));
}

#[test]
fn a_panic_site_is_never_listed_twice_for_the_same_place() {
    let bodies = inlined();
    for body in &bodies {
        let mut seen: Vec<&PanicSite> = Vec::new();
        for site in &body.sites {
            assert!(
                !seen.iter().any(|held| {
                    held.category == site.category
                        && held.sink == site.sink
                        && held.loc == site.loc
                }),
                "{} lists {:?} twice",
                body.display,
                site.category
            );
            seen.push(site);
        }
    }
}
