use std::borrow::Cow;

use seedbed_python::{TextRange, Token, TokenKind};

#[derive(Clone, Copy)]
enum Meaning {
    Kept,
    Nothing,
    Code(u32),
}

#[derive(Clone, Copy)]
pub(crate) struct Piece {
    pub(crate) range: TextRange,
    meaning: Meaning,
}

impl Piece {
    pub(crate) fn is_kept(self) -> bool {
        matches!(self.meaning, Meaning::Kept)
    }
}

#[derive(Clone, Copy)]
struct Style {
    raw: bool,
    bytes: bool,
    doubled: bool,
}

const VERBATIM: Style = Style {
    raw: true,
    bytes: false,
    doubled: false,
};

pub(crate) struct Strings<'ast> {
    pub(crate) source: &'ast str,
    pub(crate) tokens: &'ast [Token],
    pub(crate) raw_middles: &'ast [usize],
}

impl<'ast> Strings<'ast> {
    pub(crate) fn text(&self, range: TextRange) -> Cow<'ast, str> {
        let pieces = self.pieces(range);
        match pieces.as_slice() {
            [] => return Cow::Borrowed(""),
            [only] if only.is_kept() => {
                return Cow::Borrowed(slice(self.source, only.range));
            }
            _ => {}
        }
        let mut text = String::new();
        for piece in &pieces {
            append(&mut text, self.source, piece);
        }
        Cow::Owned(text)
    }

    pub(crate) fn bytes(&self, range: TextRange) -> Vec<u8> {
        let mut bytes = Vec::new();
        for piece in self.pieces(range) {
            match piece.meaning {
                Meaning::Kept => bytes.extend(slice(self.source, piece.range).as_bytes()),
                Meaning::Nothing => {}
                Meaning::Code(code) => bytes.extend(u8::try_from(code & 0xFF)),
            }
        }
        bytes
    }

    pub(crate) fn pieces(&self, range: TextRange) -> Vec<Piece> {
        let mut pieces = Vec::new();
        let first = self
            .tokens
            .partition_point(|token| token.range.start < range.start);
        if self.opens_debug(first, range) {
            self.debug(first, range, &mut pieces);
            return pieces;
        }
        for (at, token) in self.inside(first, range) {
            if token.kind == TokenKind::Lbrace {
                let rest = TextRange {
                    start: token.range.end,
                    end: range.end,
                };
                self.debug(at + 1, rest, &mut pieces);
                break;
            }
            if token.kind == TokenKind::String {
                let (content, style) = literal(self.source, token.range);
                split(self.source, content, style, &mut pieces);
            }
            if is_middle(token.kind) {
                let content = TextRange {
                    start: token.range.start,
                    end: token.range.end.min(range.end),
                };
                split(
                    self.source,
                    content,
                    self.middle_style(content),
                    &mut pieces,
                );
            }
        }
        pieces
    }

    pub(crate) fn is_one_literal(&self, range: TextRange) -> bool {
        let first = self
            .tokens
            .partition_point(|token| token.range.start < range.start);
        let literals = self
            .inside(first, range)
            .filter(|(_, token)| token.kind == TokenKind::String);
        literals.count() == 1
    }

    fn inside(
        &self,
        first: usize,
        range: TextRange,
    ) -> impl Iterator<Item = (usize, &'ast Token)> + use<'ast> {
        self.tokens
            .iter()
            .enumerate()
            .skip(first)
            .take_while(move |(_, token)| token.range.start < range.end)
    }

    fn opens_debug(&self, first: usize, range: TextRange) -> bool {
        let before = first.checked_sub(1).and_then(|at| self.tokens.get(at));
        let after_brace = before
            .is_some_and(|token| token.kind == TokenKind::Lbrace && token.range.end == range.start);
        if !after_brace {
            return false;
        }
        let mut open = 0_usize;
        for (_, token) in self.inside(first, range) {
            if is_start(token.kind) {
                open += 1;
            } else if is_end(token.kind) {
                open = open.saturating_sub(1);
            } else if open == 0 && token.kind == TokenKind::Equal {
                return true;
            }
        }
        false
    }

    fn debug(&self, first: usize, range: TextRange, pieces: &mut Vec<Piece>) {
        let mut start = range.start;
        for (_, token) in self.inside(first, range) {
            if token.kind == TokenKind::Comment {
                let end = token.range.start;
                split(self.source, TextRange { start, end }, VERBATIM, pieces);
                start = token.range.end;
            }
        }
        let end = range.end;
        split(self.source, TextRange { start, end }, VERBATIM, pieces);
    }

    fn middle_style(&self, content: TextRange) -> Style {
        Style {
            raw: self.raw_middles.binary_search(&content.start).is_ok(),
            bytes: false,
            doubled: true,
        }
    }
}

pub(crate) fn raw_middles(source: &str, tokens: &[Token]) -> Vec<usize> {
    let mut found = Vec::new();
    let mut open = Vec::new();
    for token in tokens {
        if is_start(token.kind) {
            open.push(slice(source, token.range).contains(['r', 'R']));
        } else if is_end(token.kind) {
            open.pop();
        } else if is_middle(token.kind) && open.last() == Some(&true) {
            found.push(token.range.start);
        }
    }
    found
}

pub(crate) fn append(text: &mut String, source: &str, piece: &Piece) {
    match piece.meaning {
        Meaning::Kept => text.push_str(slice(source, piece.range)),
        Meaning::Nothing => {}
        Meaning::Code(code) => match char::from_u32(code) {
            Some(character) => text.push(character),
            None => text.push_str(&surrogate(code)),
        },
    }
}

fn surrogate(code: u32) -> String {
    format!("\\u{code:04x}")
}

fn is_start(kind: TokenKind) -> bool {
    kind == TokenKind::FstringStart || kind == TokenKind::TstringStart
}

fn is_middle(kind: TokenKind) -> bool {
    kind == TokenKind::FstringMiddle || kind == TokenKind::TstringMiddle
}

fn is_end(kind: TokenKind) -> bool {
    kind == TokenKind::FstringEnd || kind == TokenKind::TstringEnd
}

fn slice(source: &str, range: TextRange) -> &str {
    source.get(range.start..range.end).unwrap_or_default()
}

fn literal(source: &str, range: TextRange) -> (TextRange, Style) {
    let text = slice(source, range);
    let prefix = text.find(['\'', '"']).unwrap_or_default();
    let (prefix, quoted) = text.split_at(prefix);
    let triple = quoted.len() >= 6 && (quoted.starts_with("'''") || quoted.starts_with("\"\"\""));
    let width = if triple { 3 } else { 1 };
    let content = TextRange {
        start: range.start + prefix.len() + width,
        end: range.end - width,
    };
    let style = Style {
        raw: prefix.contains(['r', 'R']),
        bytes: prefix.contains(['b', 'B']),
        doubled: false,
    };
    (content, style)
}

fn split(source: &str, content: TextRange, style: Style, pieces: &mut Vec<Piece>) {
    let mut start = content.start;
    let mut rest = slice(source, content).as_bytes();
    while !rest.is_empty() {
        let (width, meaning) = piece(rest, style);
        let end = start + width;
        pieces.push(Piece {
            range: TextRange { start, end },
            meaning,
        });
        start = end;
        rest = rest.get(width..).unwrap_or_default();
    }
}

fn piece(rest: &[u8], style: Style) -> (usize, Meaning) {
    match rest {
        [b'\r', b'\n', ..] => (2, Meaning::Code(10)),
        [b'\r', ..] => (1, Meaning::Code(10)),
        [b'{', b'{', ..] | [b'}', b'}', ..] if style.doubled => {
            (2, Meaning::Code(u32::from(rest[0])))
        }
        [b'\\', after @ ..] if !style.raw => escape(after, style),
        _ => (plain_width(rest, style), Meaning::Kept),
    }
}

fn plain_width(rest: &[u8], style: Style) -> usize {
    let stops = |byte: &u8| match byte {
        b'\r' => true,
        b'\\' => !style.raw,
        b'{' | b'}' => style.doubled,
        _ => false,
    };
    let found = rest.iter().skip(1).position(stops);
    found.map_or(rest.len(), |at| at + 1)
}

fn escape(after: &[u8], style: Style) -> (usize, Meaning) {
    match after {
        [b'\r', b'\n', ..] => (3, Meaning::Nothing),
        [b'\n' | b'\r', ..] => (2, Meaning::Nothing),
        [byte @ (b'\\' | b'\'' | b'"'), ..] => (2, Meaning::Code(u32::from(*byte))),
        [b'a', ..] => (2, Meaning::Code(7)),
        [b'b', ..] => (2, Meaning::Code(8)),
        [b't', ..] => (2, Meaning::Code(9)),
        [b'n', ..] => (2, Meaning::Code(10)),
        [b'v', ..] => (2, Meaning::Code(11)),
        [b'f', ..] => (2, Meaning::Code(12)),
        [b'r', ..] => (2, Meaning::Code(13)),
        [b'0'..=b'7', ..] => octal(after),
        [b'x', digits @ ..] => hexadecimal(digits, 2),
        [b'u', digits @ ..] if !style.bytes => hexadecimal(digits, 4),
        [b'U', digits @ ..] if !style.bytes => hexadecimal(digits, 8),
        [b'N', b'{', ..] if !style.bytes => named(after),
        _ => (1, Meaning::Kept),
    }
}

fn octal(digits: &[u8]) -> (usize, Meaning) {
    let mut code = 0;
    let mut width = 1;
    for digit in digits.iter().take(3) {
        if !matches!(digit, b'0'..=b'7') {
            break;
        }
        code = code * 8 + u32::from(digit - b'0');
        width += 1;
    }
    (width, Meaning::Code(code))
}

fn hexadecimal(digits: &[u8], count: usize) -> (usize, Meaning) {
    let mut code = 0;
    for at in 0..count {
        let digit = digits
            .get(at)
            .and_then(|byte| char::from(*byte).to_digit(16));
        let Some(digit) = digit else {
            return (1, Meaning::Kept);
        };
        code = code * 16 + digit;
    }
    (count + 2, Meaning::Code(code))
}

fn named(after: &[u8]) -> (usize, Meaning) {
    let close = after.iter().position(|byte| *byte == b'}');
    (close.map_or(1, |at| at + 2), Meaning::Kept)
}
