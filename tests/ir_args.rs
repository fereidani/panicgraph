//! The settings that choose what the analysis reads.

use panicgraph::{
    Backend, Detail, StdMode,
    args::{self, Command},
    run::settle_std,
};

fn parse(argv: &[&str]) -> anyhow::Result<args::Args> {
    args::parse(argv.iter().map(|s| (*s).to_owned()))
}

fn refusal(argv: &[&str]) -> String {
    format!("{:#}", parse(argv).expect_err("the settings contradict"))
}

#[test]
fn mir_is_read_unless_llvm_is_asked_for_or_mir_is_not_built() {
    let args = parse(&[]).expect("nothing asked is valid");
    let expected = if cfg!(feature = "mir") {
        Backend::Mir
    } else {
        Backend::Llvm
    };
    assert_eq!(args.backend, expected);
    assert_eq!(args.opt_level, None);

    let args = parse(&["--backend", "llvm"]).expect("llvm is valid");
    assert_eq!(args.backend, Backend::Llvm);
}

#[test]
fn the_level_is_the_profiles_own_until_one_is_named() {
    let args = parse(&["--backend", "llvm"]).expect("valid");
    assert_eq!(args.opt_level, None);

    for level in ["0", "1", "2", "3", "s", "z"] {
        let args =
            parse(&["--backend", "llvm", "--opt-level", level]).expect("valid");
        assert_eq!(args.opt_level.as_deref(), Some(level));
    }
    assert!(parse(&["--backend", "llvm", "--opt-level", "7"]).is_err());
}

#[test]
fn line_tables_are_on_unless_something_else_is_asked() {
    let args = parse(&["--backend", "llvm"]).expect("valid");
    assert_eq!(args.debuginfo, Detail::Lines);

    for (name, level) in [
        ("none", Detail::None),
        ("lines", Detail::Lines),
        ("full", Detail::Full),
    ] {
        let args =
            parse(&["--backend", "llvm", "--debuginfo", name]).expect("valid");
        assert_eq!(args.debuginfo, level);
    }
}

#[test]
fn a_setting_of_the_other_backend_is_refused_by_name() {
    assert!(
        refusal(&["--backend", "mir", "--opt-level", "3"])
            .contains("--opt-level")
    );
    assert!(
        refusal(&["--backend", "mir", "--debuginfo", "full"])
            .contains("--debuginfo")
    );
    assert!(
        refusal(&["--backend", "mir", "--opt-level", "3"])
            .contains("--backend llvm")
    );
    assert!(
        refusal(&["--backend", "llvm", "--mir-opt-level", "3"])
            .contains("--mir-opt-level")
    );
}

#[test]
fn what_only_the_mir_backend_can_do_is_refused_for_llvm() {
    for (flag, name) in [
        ("--with-tests", "--with-tests"),
        ("--verify", "--verify"),
        ("--candidates", "--candidates"),
    ] {
        let text = refusal(&["--backend", "llvm", flag]);
        assert!(text.contains(name), "{text}");
    }
}

#[test]
fn eliminated_reads_llvm_whatever_is_asked_and_refuses_mir() {
    let args = parse(&["eliminated"]).expect("valid");
    assert!(matches!(args.command, Command::Eliminated));
    assert_eq!(args.backend, Backend::Llvm);

    let text = refusal(&["eliminated", "--backend", "mir"]);
    assert!(text.contains("optimization levels"), "{text}");
}

#[test]
fn a_gate_reads_the_whole_standard_library_whichever_backend_it_uses() {
    for backend in ["mir", "llvm"] {
        let args = parse(&["check", "--backend", backend]).expect("valid");
        assert_eq!(args.std_mode, StdMode::Full, "{backend}");
        let args = parse(&["--backend", backend]).expect("valid");
        assert_eq!(args.std_mode, StdMode::Shipped, "{backend}");
    }
}

#[test]
fn a_gate_reads_the_shipped_library_where_the_toolchain_cannot_rebuild_it() {
    let args = parse(&["check", "--backend", "llvm"]).expect("valid");
    assert!(!args.std_requested);
    assert_eq!(settle_std(&args, true).expect("allowed"), StdMode::Full);
    assert_eq!(
        settle_std(&args, false).expect("falls back"),
        StdMode::Shipped,
        "cargo refuses the flag that rebuilds it outside a nightly"
    );
}

#[test]
fn the_whole_library_asked_for_by_name_is_refused_where_it_cannot_be_built() {
    let args = parse(&["--backend", "llvm", "--std", "full"]).expect("valid");
    assert!(args.std_requested);
    assert_eq!(settle_std(&args, true).expect("allowed"), StdMode::Full);
    let err = settle_std(&args, false).expect_err("it cannot be built");
    assert!(format!("{err:#}").contains("nightly"), "{err:#}");
}

#[test]
fn the_shipped_library_needs_nothing_of_the_toolchain() {
    let args = parse(&["--backend", "llvm"]).expect("valid");
    assert_eq!(settle_std(&args, false).expect("allowed"), StdMode::Shipped);
}
