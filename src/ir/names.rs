//! What a symbol says about the function behind it.
//!
//! A symbol is all a compiled artifact has to name a function by. The
//! compiler's default mangling carries the path of the item, the crate that
//! defines it, and for a generic function the arguments it was instantiated
//! with, so a readable name and the defining crate can be recovered from it
//! without any other source.

use rustc_demangle::demangle;

/// The most nested path segments a symbol is followed through on the way
/// to its crate. A real path is a handful deep.
const MAX_DEPTH: usize = 128;

/// The readable path a symbol demangles to, without hashes.
///
/// A name that is not a Rust symbol is returned as it is.
#[must_use]
pub fn display(symbol: &str) -> String {
    format!("{:#}", demangle(symbol))
}

/// Whether a symbol was produced by the compiler's mangling.
#[must_use]
pub fn is_rust(symbol: &str) -> bool {
    symbol.starts_with("_R") || symbol.starts_with("_ZN")
}

/// The last segment of a readable path, without its generic arguments.
///
/// The segments of the path are those outside any angle brackets, so the
/// leaf of `<a::B<c::D>>::method::<e::F>` is `method`.
#[must_use]
pub fn leaf(display: &str) -> &str {
    let bytes = display.as_bytes();
    let (mut depth, mut start, mut end) = (0usize, 0usize, None);
    for (at, byte) in bytes.iter().enumerate() {
        match byte {
            b'<' => {
                if depth == 0 && end.is_none() && at > start {
                    end = Some(at);
                }
                depth += 1;
            }
            b'>' => depth = depth.saturating_sub(1),
            b':' if depth == 0
                && at > 0
                && bytes.get(at - 1) == Some(&b':') =>
            {
                // The second colon of a separator. A separator followed by
                // an angle bracket starts generic arguments, not a segment.
                if bytes.get(at + 1) == Some(&b'<') {
                    end = end.or(Some(at - 1));
                } else {
                    start = at + 1;
                    end = None;
                }
            }
            _ => {}
        }
    }
    display
        .get(start..end.unwrap_or(bytes.len()))
        .unwrap_or(display)
}

/// A readable path with every generic argument taken out.
///
/// What a path is made of is what names the function; what it was
/// instantiated with is not, and can mention anything. Matching a name
/// against the arguments of a path would read `drop_glue::<panicking::X>`
/// as a panic.
#[must_use]
pub fn bare(display: &str) -> String {
    let mut depth = 0usize;
    let mut out = String::with_capacity(display.len());
    for c in display.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out
}

/// The crate that defines the item a symbol names.
///
/// The default mangling spells the path of an item starting from its crate
/// root, so the crate is the leftmost thing in it. That holds for an
/// instantiation of a generic function too: the crate that instantiated it
/// is named after the path, not in it. The older mangling flattens the path
/// into readable segments, and the crate is read off the readable name.
#[must_use]
pub fn defining_crate(symbol: &str, display: &str) -> String {
    if let Some(name) = root_of_v0(symbol) {
        return name.to_owned();
    }
    first_segment(display).unwrap_or("unknown").to_owned()
}

/// Whether a symbol's item is defined in the named crate.
///
/// The older mangling hides the defining crate of an item in a trait
/// implementation, which reads as `<Self as Trait>::item`. It was written in
/// the crate of the trait or of the type, so either one naming the crate
/// is taken as the answer.
#[must_use]
pub fn defined_in(symbol: &str, display: &str, krate: &str) -> bool {
    if let Some(name) = root_of_v0(symbol) {
        return name == krate;
    }
    if first_segment(display) == Some(krate) {
        return true;
    }
    let Some(inner) = display.strip_prefix('<') else {
        return false;
    };
    inner
        .split(" as ")
        .take(2)
        .any(|part| first_segment(part) == Some(krate))
}

/// The leading identifier of a readable path.
fn first_segment(path: &str) -> Option<&str> {
    let path = path.trim_start_matches(['<', '&', '*', '[', '(']);
    let end = path
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(path.len());
    let name = path.get(..end)?;
    (!name.is_empty()).then_some(name)
}

/// The crate at the root of a symbol in the default mangling.
fn root_of_v0(symbol: &str) -> Option<&str> {
    let mut rest = symbol.strip_prefix("_R")?;
    rest = rest.trim_start_matches(|c: char| c.is_ascii_digit());
    // Every production that starts a path either is the crate root or
    // continues into the path that comes first inside it.
    for _ in 0..MAX_DEPTH {
        let mut chars = rest.chars();
        let head = chars.next()?;
        rest = chars.as_str();
        match head {
            'C' => return identifier(skip_disambiguator(rest)),
            // A namespace letter sits between the marker and the path.
            'N' => rest = rest.get(1..)?,
            'I' => {}
            'M' | 'X' => rest = skip_disambiguator(rest),
            _ => return None,
        }
    }
    None
}

/// Drops an `s`, a base 62 number and a `_`, when the text starts with one.
fn skip_disambiguator(text: &str) -> &str {
    let Some(after) = text.strip_prefix('s') else {
        return text;
    };
    let digits = after
        .find(|c: char| !c.is_ascii_alphanumeric())
        .unwrap_or(after.len());
    after
        .get(digits..)
        .and_then(|more| more.strip_prefix('_'))
        .map_or(text, |rest| rest)
}

/// Reads a length prefixed identifier.
fn identifier(text: &str) -> Option<&str> {
    let text = text.strip_prefix('u').unwrap_or(text);
    let digits = text.find(|c: char| !c.is_ascii_digit())?;
    let len: usize = text.get(..digits)?.parse().ok()?;
    let rest = text.get(digits..)?;
    let rest = rest.strip_prefix('_').unwrap_or(rest);
    rest.get(..len)
}
