use crate::nfkc;
use std::borrow::Cow;

const BYTE_ORDER_MARK: &[u8] = b"\xef\xbb\xbf";
const BLOCK: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    pub line: usize,
    pub column: usize,
}

pub struct LineIndex<'source> {
    source: &'source [u8],
    starts: Vec<usize>,
    counted: Vec<usize>,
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
        let counted = source
            .chunks(BLOCK)
            .scan(0, |total, block| {
                let before = *total;
                *total += characters(block);
                Some(before)
            })
            .collect();
        Self {
            source,
            starts,
            counted,
        }
    }

    #[must_use]
    pub fn position(&self, offset: usize) -> Position {
        let line = self.starts.partition_point(|start| *start <= offset).max(1);
        let start = self.starts[line - 1];
        let column = if (start..=self.source.len()).contains(&offset) {
            self.characters_before(offset) - self.characters_before(start) + 1
        } else {
            1
        };
        Position { line, column }
    }

    fn characters_before(&self, offset: usize) -> usize {
        let block = offset.min(self.source.len().saturating_sub(1)) / BLOCK;
        let rest = self.source.get(block * BLOCK..offset).unwrap_or_default();
        self.counted.get(block).copied().unwrap_or_default() + characters(rest)
    }
}

fn ends_line(source: &[u8], at: usize, byte: u8) -> bool {
    byte == b'\n' || (byte == b'\r' && source.get(at + 1) != Some(&b'\n'))
}

fn characters(bytes: &[u8]) -> usize {
    bytes.iter().filter(|byte| **byte & 0xC0 != 0x80).count()
}

pub(crate) fn identifier(text: &str) -> Cow<'_, str> {
    if text.contains(is_joining) {
        let joined = text.replace(is_joining, "");
        return Cow::Owned(nfkc::normalized(&joined).into_owned());
    }
    nfkc::normalized(text)
}

fn is_joining(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\x0c' | '\r' | '\n' | '\\')
}
