use alloc::vec::Vec;

use crate::error::LexError;
use crate::scanner::scan as raw_scan;
use crate::token::{Goal, Mode, Token, TokenKind, Trivia};

#[derive(Clone, Copy)]
pub(super) struct Input<'a> {
    pub(super) src: &'a [u8],
    pub(super) entry: Option<usize>,
}

#[derive(Clone, Copy)]
pub(super) struct Reader {
    pub(super) mode: Mode,
    pub(super) entry: Option<usize>,
}

pub(super) struct Packet {
    pub(super) star: Option<Token>,
    pub(super) raw: Token,
}

impl Reader {
    fn star(self, src: &[u8], pos: usize) -> Option<Token> {
        if let Some(entry) = self.entry
            && entry < pos
            && let Ok(t) = raw_scan(src, pos, Goal::Normal, self.mode)
            && t.kind == TokenKind::Star
            && t.preceding_line_break()
        {
            return Some(t);
        }
        None
    }

    pub(super) fn read(self, src: &[u8], pos: usize, goal: Goal) -> Result<Packet, LexError> {
        let star = if matches!(goal, Goal::JsxChild) {
            None
        } else {
            self.star(src, pos)
        };
        let cursor = match &star {
            Some(t) => t.span.stop,
            None => pos,
        };
        let raw = raw_scan(src, cursor, goal, self.mode)?;
        Ok(Packet { star, raw })
    }
}

fn join(mut leading: Vec<Trivia>, raw: &[Trivia]) -> Vec<Trivia> {
    let mut i = 0;
    while i < raw.len() {
        leading.push(raw[i]);
        i += 1;
    }
    leading
}

fn logical(packet: Packet) -> Token {
    let mut raw = packet.raw;
    if let Some(star) = packet.star {
        raw.leading = join(star.leading, &raw.leading);
    }
    raw
}

pub(super) fn probe(input: Input<'_>, pos: usize, mode: Mode) -> usize {
    let reader = Reader {
        mode,
        entry: input.entry,
    };
    match reader.star(input.src, pos) {
        Some(star) => star.span.stop,
        None => pos,
    }
}

pub(super) fn scan(
    input: Input<'_>,
    pos: usize,
    goal: Goal,
    mode: Mode,
) -> Result<Token, LexError> {
    let reader = Reader {
        mode,
        entry: input.entry,
    };
    match reader.read(input.src, pos, goal) {
        Ok(packet) => Ok(logical(packet)),
        Err(e) => Err(e),
    }
}
