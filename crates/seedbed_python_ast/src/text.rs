use std::borrow::Cow;

const BYTE_ORDER_MARK: &[u8] = b"\xef\xbb\xbf";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    pub line: usize,
    pub column: usize,
}

pub struct LineIndex<'source> {
    source: &'source [u8],
    starts: Vec<usize>,
}

impl<'source> LineIndex<'source> {
    #[must_use]
    pub fn new(source: &'source [u8]) -> Self {
        let first = if source.starts_with(BYTE_ORDER_MARK) {
            BYTE_ORDER_MARK.len()
        } else {
            0
        };
        let mut starts = vec![first];
        for (at, byte) in source.iter().enumerate() {
            if ends_line(source, at, *byte) {
                starts.push(at + 1);
            }
        }
        Self { source, starts }
    }

    #[must_use]
    pub fn position(&self, offset: usize) -> Position {
        let line = self.starts.partition_point(|start| *start <= offset).max(1);
        let start = self.starts[line - 1];
        let before = self.source.get(start..offset).unwrap_or_default();
        Position {
            line,
            column: before
                .iter()
                .filter(|byte| starts_character(**byte))
                .count()
                + 1,
        }
    }
}

fn ends_line(source: &[u8], at: usize, byte: u8) -> bool {
    byte == b'\n' || (byte == b'\r' && source.get(at + 1) != Some(&b'\n'))
}

fn starts_character(byte: u8) -> bool {
    byte & 0xC0 != 0x80
}

pub(crate) fn identifier(text: &str) -> Cow<'_, str> {
    if text.contains(is_joining) {
        return Cow::Owned(text.replace(is_joining, ""));
    }
    Cow::Borrowed(text)
}

fn is_joining(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\x0c' | '\r' | '\n' | '\\')
}
