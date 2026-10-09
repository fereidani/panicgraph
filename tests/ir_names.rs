//! What the reader of LLVM IR makes of names and of the text around them.

use panicgraph::{
    Category, Termination,
    ir::{
        names::{bare, defined_in, defining_crate, display, is_rust, leaf},
        text::{TopLevel, decode_bytes, matching, name_token},
    },
    sinks,
};

const V0_FUNCTION: &str = "_RNvCsimGpxml92Z5_5probe10unwrap_opt";
const V0_INHERENT: &str = "_RNvMNtCs2GUV5EsPSwH_4core6optionINtB2_6OptionmE6unwrapCsimGpxml92Z5_5probe";
const V0_TRAIT_IMPL: &str = "_RNvXsK_NtCs1pINaTN4ggT_5alloc6stringNtB5_6StringINtNtCs2GUV5EsPSwH_4core7convert4FromReE4fromCsimGpxml92Z5_5probe";
const V0_GENERIC: &str = "_RINvNtCs2GUV5EsPSwH_4core3ptr9drop_glueNtNtCs1pINaTN4ggT_5alloc6string6StringECsimGpxml92Z5_5probe";
const LEGACY_FUNCTION: &str =
    "_ZN4core6option13unwrap_failed17h0123456789abcdefE";
const LEGACY_TRAIT_IMPL: &str = "_ZN76_$LT$alloc..string..String$u20$as$u20$core..convert..From$LT$$RF$str$GT$$GT$4from17h0123456789abcdefE";

#[test]
fn a_symbol_demangles_to_its_path_without_hashes() {
    assert_eq!(display(V0_FUNCTION), "probe::unwrap_opt");
    assert_eq!(display(LEGACY_FUNCTION), "core::option::unwrap_failed");
    assert_eq!(display("isatty"), "isatty", "a plain name is left as it is");
}

#[test]
fn only_the_compilers_own_mangling_is_rust() {
    assert!(is_rust(V0_FUNCTION));
    assert!(is_rust(LEGACY_FUNCTION));
    assert!(!is_rust("memcpy"));
    assert!(!is_rust("llvm.trap"));
}

#[test]
fn the_crate_is_at_the_root_of_a_default_mangled_symbol() {
    for (symbol, krate) in [
        (V0_FUNCTION, "probe"),
        (V0_INHERENT, "core"),
        (V0_TRAIT_IMPL, "alloc"),
        (V0_GENERIC, "core"),
    ] {
        assert_eq!(defining_crate(symbol, &display(symbol)), krate, "{symbol}");
        assert!(defined_in(symbol, &display(symbol), krate), "{symbol}");
    }
}

#[test]
fn an_instantiation_is_defined_where_its_item_is_not_where_it_was_made() {
    // The crate that instantiated it is named after the path, not in it.
    assert!(!defined_in(V0_INHERENT, &display(V0_INHERENT), "probe"));
    assert!(!defined_in(V0_GENERIC, &display(V0_GENERIC), "probe"));
}

#[test]
fn the_crate_of_an_older_mangled_symbol_is_read_off_its_name() {
    assert_eq!(
        defining_crate(LEGACY_FUNCTION, &display(LEGACY_FUNCTION)),
        "core"
    );
    assert!(defined_in(
        LEGACY_FUNCTION,
        &display(LEGACY_FUNCTION),
        "core"
    ));
    assert!(!defined_in(
        LEGACY_FUNCTION,
        &display(LEGACY_FUNCTION),
        "probe"
    ));
}

#[test]
fn an_older_trait_impl_belongs_to_the_crate_of_the_type_or_of_the_trait() {
    let shown = display(LEGACY_TRAIT_IMPL);
    assert!(defined_in(LEGACY_TRAIT_IMPL, &shown, "alloc"), "{shown}");
    assert!(defined_in(LEGACY_TRAIT_IMPL, &shown, "core"), "{shown}");
    assert!(!defined_in(LEGACY_TRAIT_IMPL, &shown, "probe"), "{shown}");
}

#[test]
fn the_leaf_of_a_path_ignores_generic_arguments() {
    for (path, want) in [
        ("core::option::unwrap_failed", "unwrap_failed"),
        ("core::ptr::drop_glue::<alloc::string::String>", "drop_glue"),
        ("<a::B<c::D>>::method::<e::F>", "method"),
        (
            "<hashbrown::raw::Fallibility>::capacity_overflow",
            "capacity_overflow",
        ),
        ("<alloc::vec::Vec<u8>>::push", "push"),
        ("main", "main"),
    ] {
        assert_eq!(leaf(path), want, "{path}");
    }
}

#[test]
fn a_bare_path_has_no_generic_arguments_to_match_a_name_against() {
    assert_eq!(
        bare("core::ptr::drop_glue::<core::panicking::X>"),
        "core::ptr::drop_glue::"
    );
    assert_eq!(bare("<alloc::vec::Vec<u8>>::push"), "::push");
}

#[test]
fn a_panic_entry_point_is_found_by_its_path() {
    let sink = sinks::lookup("core::panicking::panic_bounds_check")
        .expect("the bounds check is an entry point");
    assert_eq!(sink.raises, &[(Category::Index, Termination::Unwind)]);
    assert_eq!(sink.reason, Some("index out of bounds"));

    let funnel = sinks::lookup("alloc::raw_vec::handle_error")
        .expect("the growth funnel is an entry point");
    assert_eq!(
        funnel.raises,
        &[
            (Category::CapacityOverflow, Termination::Unwind),
            (Category::AllocFailure, Termination::Abort)
        ]
    );
}

#[test]
fn the_name_of_a_generic_argument_does_not_make_a_function_a_panic() {
    let shown = "core::ptr::drop_glue::<core::panicking::X>";
    assert!(sinks::lookup(shown).is_some(), "matched as written");
    assert!(
        sinks::lookup(&bare(shown)).is_none(),
        "the arguments are not part of the name"
    );
}

#[test]
fn a_funnel_by_name_only_counts_outside_the_crate_under_analysis() {
    assert!(sinks::funnel("oom", "hashbrown", false).is_some());
    assert!(
        sinks::funnel("oom", "probe", true).is_none(),
        "a local function that happens to be called oom may index or unwrap"
    );
    assert!(
        sinks::funnel("precondition_check", "hashbrown", false).is_none(),
        "only the standard library's macro generates a precondition check"
    );
    assert!(sinks::funnel("precondition_check", "core", false).is_some());
}

#[test]
fn a_list_splits_at_the_commas_outside_brackets_and_quotes() {
    let items: Vec<&str> = TopLevel::new(
        r#"ptr noundef @a, i64 4, ptr inttoptr (i64 13 to ptr), ptr @"x,y""#,
    )
    .collect();
    assert_eq!(
        items,
        [
            "ptr noundef @a",
            "i64 4",
            "ptr inttoptr (i64 13 to ptr)",
            r#"ptr @"x,y""#
        ]
    );
}

#[test]
fn a_name_may_be_plain_or_quoted() {
    assert_eq!(
        name_token("@alloc_1b14, align 8"),
        Some(("alloc_1b14", ", align 8"))
    );
    assert_eq!(name_token(r#"%"a block"(x)"#), Some(("a block", "(x)")));
    assert_eq!(name_token("not a name"), None);
}

#[test]
fn a_bracket_is_matched_through_nested_brackets_and_strings() {
    let text = r#"(ptr range(i64 0, 2), ")" )tail"#;
    let close = matching(text, 0).expect("the first bracket closes");
    assert_eq!(&text[close..], ")tail");
}

#[test]
fn a_constant_string_decodes_its_escapes() {
    let mut out = Vec::new();
    decode_bytes(r"src/lib.rs\00\5Cx\22", &mut out);
    assert_eq!(out, b"src/lib.rs\0\\x\"");
}
