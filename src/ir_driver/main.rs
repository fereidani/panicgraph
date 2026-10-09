//! Compiler wrapper that records panic facts from LLVM IR.
//!
//! Cargo runs this in place of `rustc` through `RUSTC_WRAPPER`. The compiler
//! is run as it would have been, with the IR added to what it writes; once
//! it has finished, the IR is read, the facts in it are written to the
//! directory named by `PANICGRAPH_OUT`, and the IR is deleted, since a build
//! of any size produces more of it than is worth keeping.
//!
//! Nothing here links the compiler, so unlike the driver that reads MIR this
//! builds on any toolchain and runs against the one it is run under.

mod job;

use std::{
    env, fs,
    hash::{DefaultHasher, Hash, Hasher},
    panic::AssertUnwindSafe,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use anyhow::{Context, Result, bail};
use job::{Job, Settings};
use panicgraph::{
    Artifact, Backend, BuildConfig, Detail, StdMode,
    ir::{Extractor, Options},
};

/// Directory the wrapper writes artifacts into.
const OUT_DIR: &str = "PANICGRAPH_OUT";

/// Cargo profile the build is running under, supplied by the front end.
const PROFILE: &str = "PANICGRAPH_PROFILE";

/// Which standard library the front end arranged for.
const STD_MODE: &str = "PANICGRAPH_STD_MODE";

/// The optimization level the front end asked for, if any.
const OPT_LEVEL: &str = "PANICGRAPH_OPT_LEVEL";

/// The amount of debug information the front end asked for, if any.
const DEBUGINFO: &str = "PANICGRAPH_DEBUGINFO";

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match run(&args) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("panicgraph: {err:#}");
            ExitCode::from(2)
        }
    }
}

fn run(args: &[String]) -> Result<ExitCode> {
    // Cargo passes the real compiler first, then the compiler's arguments.
    let Some((rustc, rest)) = args.get(1..).and_then(<[String]>::split_first)
    else {
        bail!("expected the path of the compiler as the first argument");
    };
    let out = env::var_os(OUT_DIR).map(PathBuf::from);
    let job = out.as_ref().and_then(|_| Job::read(rest));
    let (Some(out), Some(job)) = (out, job) else {
        return exit_of(Command::new(rustc).args(rest).status());
    };

    let settings = settings();
    let version = version(rustc);
    // Only a nightly compiler accepts the flags that keep the IR complete.
    let nightly = version.contains("nightly") || version.contains("-dev");
    let primary = env::var_os("CARGO_PRIMARY_PACKAGE").is_some();
    let status = Command::new(rustc)
        .args(rest)
        .args(job.flags(&settings, nightly, primary))
        .status()
        .context("could not run the compiler")?;
    if !status.success() {
        return exit_of(Ok(status));
    }
    // This runs inside someone else's build, after their crate compiled. A
    // failure to record facts must not fail it, and neither must a mistake in
    // reading a form of IR that has not been met before, so that is caught
    // and said as well.
    let recorded = std::panic::catch_unwind(AssertUnwindSafe(|| {
        record(&version, &job, &settings, &out)
    }));
    let failure = match recorded {
        Ok(Ok(())) => None,
        Ok(Err(err)) => Some(format!("{err:#}")),
        Err(_) => Some("the reader of the IR stopped unexpectedly".to_owned()),
    };
    if let Some(reason) = failure {
        // The artifact of an earlier build is removed so that it is not read
        // as though it described this one.
        eprintln!("panicgraph: could not record `{}`: {reason}", job.krate);
        let _ = fs::remove_file(artifact_path(&out, &job));
    }
    Ok(ExitCode::SUCCESS)
}

fn exit_of(
    status: std::io::Result<std::process::ExitStatus>,
) -> Result<ExitCode> {
    let status = status.context("could not run the compiler")?;
    Ok(status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .map_or(ExitCode::FAILURE, ExitCode::from))
}

/// What the front end asked for.
fn settings() -> Settings {
    Settings {
        opt_level: env::var(OPT_LEVEL).ok().filter(|v| !v.is_empty()),
        debuginfo: env::var(DEBUGINFO)
            .ok()
            .and_then(|name| Detail::from_name(&name)),
    }
}

/// Reads the IR a compilation wrote and records what it shows.
fn record(
    version: &str,
    job: &Job,
    settings: &Settings,
    out: &Path,
) -> Result<()> {
    let files = ir_files(job)?;
    let primary = env::var_os("CARGO_PRIMARY_PACKAGE").is_some();
    let mut extractor = Extractor::new(Options {
        krate: job.krate.clone(),
        primary,
    });
    for file in &files {
        let bytes = fs::read(file)
            .with_context(|| format!("could not read {}", file.display()))?;
        // The files are only ever read once, and are large, so they go as
        // soon as they have been.
        let _ = fs::remove_file(file);
        extractor.add_module(&String::from_utf8_lossy(&bytes));
    }
    let artifact = Artifact {
        krate: job.krate.clone(),
        source: std::path::absolute(&job.input)
            .ok()
            .map(|path| path.to_string_lossy().into_owned()),
        test: false,
        config: config(version, job, settings),
        bodies: extractor.finish(),
        reified: Vec::new(),
        coerced: Vec::new(),
    };
    fs::create_dir_all(out)
        .with_context(|| format!("could not create {}", out.display()))?;
    let json = serde_json::to_vec(&artifact)?;
    let path = artifact_path(out, job);
    fs::write(&path, json)
        .with_context(|| format!("could not write {}", path.display()))
}

/// The IR files of a compilation, in a fixed order.
///
/// A crate compiled to one module has one file and a crate compiled to
/// several has one for each, named after the module.
fn ir_files(job: &Job) -> Result<Vec<PathBuf>> {
    let stem = format!("{}{}", job.krate, job.extra);
    let mut files = Vec::new();
    let entries = fs::read_dir(&job.out_dir)
        .with_context(|| format!("could not read {}", job.out_dir.display()))?;
    for entry in entries.filter_map(Result::ok) {
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        let owned = name
            .strip_prefix(&stem)
            .is_some_and(|rest| rest.starts_with('.'));
        let is_ir = Path::new(name).extension().is_some_and(|e| e == "ll");
        if owned && is_ir {
            files.push(entry.path());
        }
    }
    files.sort();
    if files.is_empty() {
        bail!(
            "the compiler wrote no IR for it in {}",
            job.out_dir.display()
        );
    }
    Ok(files)
}

/// The configuration a compilation ran under.
fn config(version: &str, job: &Job, settings: &Settings) -> BuildConfig {
    let raw = env::var(STD_MODE).unwrap_or_default();
    BuildConfig {
        rustc: version.to_owned(),
        profile: env::var(PROFILE).unwrap_or_else(|_| "unknown".to_owned()),
        debug_assertions: job.debug_assertions,
        overflow_checks: job.overflow_checks,
        std_mode: StdMode::from_name(&raw).unwrap_or(StdMode::Shipped),
        mir_opt_level: None,
        backend: Backend::Llvm,
        opt_level: Some(job.level(settings)),
        debuginfo: Some(job.detail(settings)),
    }
}

/// The compiler's version, as the report prints it.
fn version(rustc: &str) -> String {
    let text = Command::new(rustc)
        .arg("--version")
        .output()
        .ok()
        .and_then(|out| String::from_utf8(out.stdout).ok())
        .unwrap_or_default();
    let line = text.lines().next().unwrap_or_default().trim();
    line.strip_prefix("rustc ").unwrap_or(line).to_owned()
}

/// The file name for this compilation's artifact, one per cargo target.
fn artifact_path(out: &Path, job: &Job) -> PathBuf {
    let mut hasher = DefaultHasher::new();
    job.input.hash(&mut hasher);
    job.crate_types.hash(&mut hasher);
    out.join(format!("target-{:016x}.json", hasher.finish()))
}
