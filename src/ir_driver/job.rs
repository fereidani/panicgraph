//! What the wrapper reads out of one compiler invocation.

use std::path::{Path, PathBuf};

use panicgraph::Detail;

/// The settings the front end hands the wrapper through the environment.
#[derive(Debug, Clone, Default)]
pub struct Settings {
    /// The optimization level to compile at, when it was asked for.
    pub opt_level: Option<String>,
    /// How much debug information to compile with, when it was asked for.
    pub debuginfo: Option<Detail>,
}

/// One compilation the wrapper records.
#[derive(Debug, Clone)]
pub struct Job {
    /// The crate being compiled.
    pub krate: String,
    /// The crate root.
    pub input: PathBuf,
    /// Where the compiler puts its output.
    pub out_dir: PathBuf,
    /// The suffix the compiler puts on the names of its output.
    pub extra: String,
    /// The kinds of crate being built.
    pub crate_types: Vec<String>,
    /// The optimization level the build would use unasked.
    pub opt_level: String,
    /// Whether debug assertions are on in that build.
    pub debug_assertions: bool,
    /// Whether overflow checks are on in that build.
    pub overflow_checks: bool,
    /// The debug information the build would carry unasked.
    pub detail: Detail,
}

impl Job {
    /// Reads an invocation, or says it is not one worth recording.
    ///
    /// Cargo also asks the compiler about itself, builds scripts and
    /// procedural macros that run on the host, and checks crates without
    /// generating code. None of those produce IR that describes the
    /// program, so none is recorded.
    #[must_use]
    pub fn read(args: &[String]) -> Option<Self> {
        if args.iter().any(|arg| {
            arg == "-vV"
                || arg == "-V"
                || arg == "--version"
                || arg.starts_with("--print")
        }) {
            return None;
        }
        let krate = value_of(args, "--crate-name")?;
        if krate == "___" || krate.starts_with("build_script_") {
            return None;
        }
        let crate_types = values_of(args, "--crate-type");
        if crate_types.iter().any(|kind| kind == "proc-macro") {
            return None;
        }
        // A test harness is a program of its own, not the crate.
        if args.iter().any(|arg| arg == "--test") {
            return None;
        }
        let emits = values_of(args, "--emit");
        if !emits
            .iter()
            .any(|list| list.split(',').any(|e| e == "link"))
        {
            return None;
        }
        let input = args.iter().find(|arg| {
            !arg.starts_with('-')
                && Path::new(arg).extension().is_some_and(|e| e == "rs")
        })?;
        let codegen = Codegen::read(args);
        let opt_level = codegen.last("opt-level").unwrap_or("0").to_owned();
        let debug_assertions = codegen
            .last("debug-assertions")
            .map_or(opt_level == "0", is_on);
        let overflow_checks = codegen
            .last("overflow-checks")
            .map_or(debug_assertions, is_on);
        let detail = codegen
            .last("debuginfo")
            .map_or(Detail::None, Detail::from_rustc);
        Some(Self {
            krate,
            input: PathBuf::from(input),
            out_dir: PathBuf::from(value_of(args, "--out-dir")?),
            extra: codegen
                .last("extra-filename")
                .unwrap_or_default()
                .to_owned(),
            crate_types,
            opt_level,
            debug_assertions,
            overflow_checks,
            detail,
        })
    }

    /// The flags that make the build what was asked for.
    ///
    /// Compiling at a level other than the one the profile names would also
    /// change whether debug assertions and overflow checks are on, since
    /// both default from the level. They are pinned to what the profile
    /// would have had, so a comparison between two levels compares the
    /// optimizer and not the program.
    ///
    /// A nightly compiler is also asked for two things the IR needs. It is
    /// told not to share generic functions with the libraries it links, which
    /// at low optimization levels it would do by calling the standard
    /// library's copy of an instantiation, leaving no body here to read.
    /// And `primary`, the crate under analysis, is told to give every
    /// function a body of its own: by default it leaves a small function out
    /// of the crate that defines it and copies it into each caller, so a
    /// function nothing in the crate calls would have no IR at all.
    #[must_use]
    pub fn flags(
        &self,
        settings: &Settings,
        nightly: bool,
        primary: bool,
    ) -> Vec<String> {
        let mut out = vec!["--emit=llvm-ir".to_owned()];
        if nightly {
            out.push("-Zshare-generics=no".to_owned());
            if primary {
                out.push("-Zcross-crate-inline-threshold=never".to_owned());
            }
        }
        let mut codegen = |text: String| {
            out.push("-C".to_owned());
            out.push(text);
        };
        if let Some(level) = &settings.opt_level {
            codegen(format!("opt-level={level}"));
            codegen(format!(
                "debug-assertions={}",
                on_off(self.debug_assertions)
            ));
            codegen(format!(
                "overflow-checks={}",
                on_off(self.overflow_checks)
            ));
        }
        if let Some(detail) = settings.debuginfo {
            codegen(format!("debuginfo={}", detail.rustc_value()));
        }
        out
    }

    /// The optimization level the recorded build ran at.
    #[must_use]
    pub fn level(&self, settings: &Settings) -> String {
        settings
            .opt_level
            .clone()
            .unwrap_or_else(|| self.opt_level.clone())
    }

    /// The debug information the recorded build carried.
    #[must_use]
    pub fn detail(&self, settings: &Settings) -> Detail {
        settings.debuginfo.unwrap_or(self.detail)
    }
}

const fn on_off(on: bool) -> &'static str {
    if on { "on" } else { "off" }
}

fn is_on(value: &str) -> bool {
    matches!(value, "" | "on" | "yes" | "y" | "true")
}

/// The `-C` options of an invocation, in the order they were given.
struct Codegen {
    options: Vec<(String, String)>,
}

impl Codegen {
    fn read(args: &[String]) -> Self {
        let mut options = Vec::new();
        let mut items = args.iter();
        while let Some(arg) = items.next() {
            let text = match arg.as_str() {
                "-C" | "--codegen" => items.next().map(String::as_str),
                other => other.strip_prefix("-C"),
            };
            let Some(text) = text else {
                continue;
            };
            let (key, value) = text.split_once('=').unwrap_or((text, ""));
            options.push((key.to_owned(), value.to_owned()));
        }
        Self { options }
    }

    /// The value of the last option of that name; the compiler lets a later
    /// one override an earlier one.
    fn last(&self, key: &str) -> Option<&str> {
        self.options
            .iter()
            .rev()
            .find(|(name, _)| name == key)
            .map(|(_, value)| value.as_str())
    }
}

/// Every value a flag was given, whether as `--flag value` or `--flag=value`.
fn values_of(args: &[String], flag: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut items = args.iter();
    while let Some(arg) = items.next() {
        if arg == flag {
            out.extend(items.next().cloned());
        } else if let Some(value) = arg
            .strip_prefix(flag)
            .and_then(|rest| rest.strip_prefix('='))
        {
            out.push(value.to_owned());
        }
    }
    out
}

fn value_of(args: &[String], flag: &str) -> Option<String> {
    values_of(args, flag).pop()
}
