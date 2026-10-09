//! A crate whose panics the optimizer removes for some callers and keeps for
//! others, used to pin what reading LLVM IR reports.
//!
//! A `must_` function reaches the panic its name gives however far the
//! optimizer goes. A `clean_` function is clean once the optimizer has run
//! and was not before, which is the difference being measured.

use std::sync::atomic::{AtomicUsize, Ordering};

static CALLS: AtomicUsize = AtomicUsize::new(0);

/// Counts, so that no optimizer can remove a call to it.
#[inline(never)]
pub fn log(at: usize) {
    CALLS.fetch_add(at, Ordering::Relaxed);
}

/// Indexes after a call it cannot lose, and is always inlined, so each caller
/// holds a copy folded against what that caller passes.
#[inline(always)]
fn helper(v: &[u8], at: usize) -> u8 {
    log(at);
    v[at]
}

/// Clean once optimized: the index is guarded, so the check folds away and
/// only the call to `log` is left of the helper.
pub fn clean_guarded_caller(v: &[u8]) -> u8 {
    if v.len() > 3 { helper(v, 3) } else { 0 }
}

/// Reaches `index`: any position may be passed, so the check stays.
pub fn must_open_caller(v: &[u8], at: usize) -> u8 {
    helper(v, at)
}

/// Clean once optimized: the divisor is not zero where the division is.
pub fn clean_checked_divide(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a / b }
}

/// Reaches `divide-by-zero`: nothing says the divisor is not zero.
pub fn must_divide(a: u32, b: u32) -> u32 {
    a / b
}

/// Does not reach `explicit`: the assertion unwinds only as far as the
/// catch, and at high levels the body of the catch is inlined into this
/// function.
pub fn clean_caught(x: u32) -> u32 {
    std::panic::catch_unwind(move || {
        assert!(x < 10, "x is too big");
        x
    })
    .unwrap_or(0)
}

/// Reaches `refcount-overflow`: cloning aborts when the count would wrap,
/// and the check is inlined into this function.
pub fn must_clone_rc(rc: &std::rc::Rc<u32>) -> std::rc::Rc<u32> {
    rc.clone()
}

/// Reaches `index`. Small, and called by nothing in the crate, so the
/// compiler would copy it into its callers and leave it out of the crate
/// unless asked to keep it.
pub fn must_unused_small(v: &[u8], at: usize) -> u8 {
    v[at]
}
