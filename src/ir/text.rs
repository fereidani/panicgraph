//! Lexical helpers for the textual form of LLVM IR.
//!
//! The text the compiler emits is regular: one instruction per line, names
//! that are either plain identifiers or quoted, and strings in which every
//! unusual byte is escaped. These helpers read exactly that and nothing
//! more, so that a line they do not understand is skipped rather than
//! misread.

/// Splits text at the commas that sit outside quotes and brackets.
///
/// Arguments, fields and clauses are all comma separated lists whose items
/// may themselves contain commas inside parentheses, braces or strings.
#[derive(Debug, Clone)]
pub struct TopLevel<'a> {
    rest: Option<&'a str>,
}

impl<'a> TopLevel<'a> {
    /// Starts splitting `text`.
    #[must_use]
    pub const fn new(text: &'a str) -> Self {
        Self { rest: Some(text) }
    }
}

impl<'a> Iterator for TopLevel<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<&'a str> {
        let text = self.rest?;
        let mut depth = 0u32;
        let mut quoted = false;
        for (at, byte) in text.bytes().enumerate() {
            match byte {
                b'"' => quoted = !quoted,
                _ if quoted => {}
                b'(' | b'[' | b'{' | b'<' => depth += 1,
                b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
                b',' if depth == 0 => {
                    self.rest = text.get(at + 1..);
                    return text.get(..at).map(str::trim);
                }
                _ => {}
            }
        }
        self.rest = None;
        let last = text.trim();
        (!last.is_empty()).then_some(last)
    }
}

/// Reads a `@name` or `%name` token and returns it with the text after it.
///
/// The sigil is dropped and so are the quotes of a quoted name. The escapes
/// inside a quoted name are left as written, which is consistent between
/// the place a name is declared and the places it is used.
#[must_use]
pub fn name_token(text: &str) -> Option<(&str, &str)> {
    let body = text.strip_prefix(['@', '%'])?;
    if let Some(quoted) = body.strip_prefix('"') {
        let end = quoted.find('"')?;
        return Some((quoted.get(..end)?, quoted.get(end + 1..)?));
    }
    let end = body
        .find(|c: char| {
            !(c.is_ascii_alphanumeric() || matches!(c, '$' | '.' | '_' | '-'))
        })
        .unwrap_or(body.len());
    (end > 0).then(|| (&body[..end], &body[end..]))
}

/// The position of the bracket that closes the one at `open`.
///
/// Quoted text is skipped, since a name or a string may hold a bracket.
#[must_use]
pub fn matching(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0u32;
    let mut quoted = false;
    for (at, byte) in text.bytes().enumerate().skip(open) {
        match byte {
            b'"' => quoted = !quoted,
            _ if quoted => {}
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

/// The number written right after `marker`, when the marker is there.
#[must_use]
pub fn number_after(text: &str, marker: &str) -> Option<u32> {
    let at = text.find(marker)? + marker.len();
    let digits = text.get(at..)?;
    let end = digits
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(digits.len());
    digits.get(..end)?.parse().ok()
}

/// The number written right after the last occurrence of `marker`.
#[must_use]
pub fn last_number_after(text: &str, marker: &str) -> Option<u32> {
    let at = text.rfind(marker)? + marker.len();
    let digits = text.get(at..)?;
    let end = digits
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(digits.len());
    digits.get(..end)?.parse().ok()
}

/// Appends the bytes a `c"..."` string stands for to `out`.
///
/// Every byte outside printable ASCII is written as a backslash and two
/// hexadecimal digits, and a backslash is doubled.
pub fn decode_bytes(escaped: &str, out: &mut Vec<u8>) {
    let mut bytes = escaped.bytes();
    while let Some(byte) = bytes.next() {
        if byte != b'\\' {
            out.push(byte);
            continue;
        }
        let Some(high) = bytes.next() else {
            out.push(byte);
            break;
        };
        if high == b'\\' {
            out.push(b'\\');
            continue;
        }
        match (hex(high), bytes.next().and_then(hex)) {
            (Some(high), Some(low)) => out.push(high << 4 | low),
            _ => out.push(byte),
        }
    }
}

const fn hex(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

/// The escaped contents of the first `c"..."` string in `text`.
#[must_use]
pub fn c_string(text: &str) -> Option<&str> {
    let start = text.find("c\"")? + 2;
    let rest = text.get(start..)?;
    rest.get(..rest.find('"')?)
}

/// The integer a trailing operand spells, such as `4` in `i64 noundef 4`.
#[must_use]
pub fn trailing_integer(operand: &str) -> Option<u64> {
    operand.split_whitespace().next_back()?.parse().ok()
}

/// Whether `word` appears in `text` as a whole word.
#[must_use]
pub fn has_word(text: &str, word: &str) -> bool {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|part| part == word)
}
