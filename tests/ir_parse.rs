//! What the parser keeps of the text of an LLVM module.

use panicgraph::ir::{
    module::{Callee, End, Inst, Module},
    parse,
};

const MODULE: &str = r#"; ModuleID = 'probe'
target triple = "x86_64-unknown-linux-gnu"

@alloc_file = private unnamed_addr constant [11 x i8] c"src/lib.rs\00", align 1, !guid !0
@alias_of_work = internal unnamed_addr alias void (ptr), ptr @work

; probe::work
; Function Attrs: nounwind
define void @work(ptr %p, i64 %n) unnamed_addr #1 personality ptr @rust_eh_personality !dbg !16 !guid !21 {
start:
  %0 = load ptr, ptr %p, align 8, !invariant.load !20, !nonnull !20
  %1 = alloca [16 x i8], align 8
  switch i64 %n, label %other [
    i64 0, label %zero
    i64 1, label %one
  ], !dbg !22

zero:                                             ; preds = %start
; call probe::log
  invoke void @log(i64 0)
          to label %done unwind label %cleanup, !dbg !23

one:                                              ; preds = %start
  %2 = tail call i32 %0(ptr %p, i32 1), !dbg !24
  call void asm sideeffect unwind "nop", ""(), !dbg !25
  br label %done

"odd block":                                      ; preds = %start
  call void @llvm.dbg.value(metadata i64 %n, metadata !1, metadata !DIExpression()), !dbg !26
  br label %done

other:
  unreachable

cleanup:                                          ; preds = %zero
  %3 = landingpad { ptr, i32 }
          cleanup
          catch ptr null
  call void @drop(ptr %p) #2, !dbg !27
  resume { ptr, i32 } %3

done:
  ret void
}

declare void @log(i64)

attributes #1 = { nounwind nonlazybind uwtable "probe-stack"="inline-asm" }
attributes #2 = { cold noreturn memory(argmem: read) }
"#;

fn module() -> Module<'static> {
    parse(MODULE)
}

#[test]
fn a_function_keeps_its_name_its_group_and_its_debug_description() {
    let module = module();
    let [work] = module.functions.as_slice() else {
        panic!("one function is defined, and declarations are not kept");
    };
    assert_eq!(work.name, "work");
    assert_eq!(work.group, Some(1));
    assert_eq!(work.dbg, Some(16));
    assert!(module.attrs(work.group).nounwind);
}

#[test]
fn an_attribute_group_is_nounwind_only_when_it_says_so() {
    let module = module();
    assert!(module.attrs(Some(1)).nounwind);
    assert!(
        !module.attrs(Some(2)).nounwind,
        "a word inside a string or a parenthesis is not an attribute"
    );
    assert!(!module.attrs(None).nounwind);
}

#[test]
fn blocks_are_found_by_their_label_even_when_quoted_or_unnamed() {
    let module = module();
    let labels: Vec<&str> = module.functions[0]
        .blocks
        .iter()
        .map(|block| block.label)
        .collect();
    assert_eq!(
        labels,
        [
            "start",
            "zero",
            "one",
            "odd block",
            "other",
            "cleanup",
            "done"
        ]
    );
}

#[test]
fn a_switch_over_several_lines_names_every_target() {
    let module = module();
    let start = &module.functions[0].blocks[0];
    let targets: Vec<&str> = start.exits.iter().map(|exit| exit.to).collect();
    assert_eq!(targets, ["other", "zero", "one"]);
    assert!(start.exits.iter().all(|exit| !exit.unwind));
}

#[test]
fn an_invoke_over_two_lines_has_a_normal_and_an_unwind_edge() {
    let module = module();
    let zero = &module.functions[0].blocks[1];
    let edges: Vec<(&str, bool)> = zero
        .exits
        .iter()
        .map(|exit| (exit.to, exit.unwind))
        .collect();
    assert_eq!(edges, [("done", false), ("cleanup", true)]);
    let [Inst::Call(call)] = zero.insts.as_slice() else {
        panic!("the invoke is the block's one call");
    };
    assert!(call.invoke);
    assert_eq!(call.callee, Callee::Direct("log"));
    assert_eq!(call.dbg, Some(23));
}

#[test]
fn a_call_through_a_vtable_load_is_told_from_one_through_a_pointer() {
    let module = module();
    let one = &module.functions[0].blocks[2];
    let callees: Vec<Callee<'_>> = one
        .insts
        .iter()
        .filter_map(|inst| match inst {
            Inst::Call(call) => Some(call.callee),
            Inst::Pad(_) => None,
        })
        .collect();
    assert_eq!(
        callees,
        [
            Callee::Indirect { vtable: true },
            Callee::Asm { unwinds: true }
        ]
    );
}

#[test]
fn a_landing_pad_keeps_every_clause_it_was_given() {
    let module = module();
    let cleanup = &module.functions[0].blocks[5];
    let Some(Inst::Pad(pad)) = cleanup.insts.first() else {
        panic!("the block begins with its pad");
    };
    assert!(pad.cleanup && pad.catches && !pad.filters);
    assert_eq!(cleanup.end, End::Resume);
}

#[test]
fn a_call_carries_its_attribute_group_and_nothing_else_of_the_line() {
    let module = module();
    let cleanup = &module.functions[0].blocks[5];
    let Some(Inst::Call(call)) = cleanup.insts.get(1) else {
        panic!("the pad is followed by a call");
    };
    assert_eq!(call.group, Some(2));
    assert_eq!(call.dbg, Some(27));
    assert_eq!(call.args, "ptr %p");
}

#[test]
fn a_block_that_cannot_be_left_is_marked_so() {
    let module = module();
    let blocks = &module.functions[0].blocks;
    assert_eq!(blocks[4].end, End::Unreachable);
    assert_eq!(blocks[6].end, End::Return);
}

#[test]
fn an_intrinsic_that_only_describes_the_program_is_still_a_call_to_ignore() {
    let module = module();
    let odd = &module.functions[0].blocks[3];
    let calls: Vec<Callee<'_>> = odd
        .insts
        .iter()
        .filter_map(|inst| match inst {
            Inst::Call(call) => Some(call.callee),
            Inst::Pad(_) => None,
        })
        .collect();
    assert_eq!(calls, [Callee::Direct("llvm.dbg.value")]);
}

#[test]
fn an_alias_resolves_to_the_function_it_stands_for() {
    let module = module();
    assert_eq!(module.resolve("alias_of_work"), "work");
    assert_eq!(module.resolve("work"), "work");
}

#[test]
fn a_string_global_decodes_to_its_bytes() {
    let module = module();
    assert_eq!(
        module.string_of("alloc_file").as_deref(),
        Some(&b"src/lib.rs\0"[..])
    );
    assert_eq!(module.string_of("missing"), None);
}

#[test]
fn a_call_whose_callee_cannot_be_made_out_is_kept_as_unknown() {
    let module = parse(
        "define void @f() {\nstart:\n  call void bitcast (ptr undef to ptr)()\n  ret void\n}\n",
    );
    let Some(Inst::Call(call)) = module.functions[0].blocks[0].insts.first()
    else {
        panic!("the call is kept");
    };
    assert_eq!(call.callee, Callee::Unknown);
}

#[test]
fn text_that_is_not_a_module_parses_to_nothing_rather_than_failing() {
    let module = parse("this is\nnot ir\n  at all\n");
    assert!(module.functions.is_empty());
}
