/// Maximum nesting depth of a formula or term. Deeper input is rejected with an error.
pub const MAX_DEPTH: usize = 10_000;

/// The error message for input nested deeper than [`MAX_DEPTH`]
pub(crate) fn too_deep() -> String {
    format!("the formula is nested too deeply (more than {MAX_DEPTH} levels)")
}

const STACK_BYTES: usize = 512 << 20;

/// Run `f` with enough stack space to recurse over formulas nested up to [`MAX_DEPTH`] levels, and over BDDs with
/// many variables. The space is reserved, but only the part which is used takes up memory.
pub fn with_deep_stack<T>(f: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(STACK_BYTES / 2, STACK_BYTES, f)
}
