use alloc::vec::Vec;

use crate::error::{LexError, ParseError};
use crate::parser::full::javascript::SourceType;
use crate::scanner::scan as raw_scan;
use crate::token::{Goal, Mode, Token, TokenKind, Trivia};
use crate::trace::{Slot, Trace, take_slot};

pub(super) struct Ahead {
    pub(super) pos: usize,
    mode: Mode,
    token: Result<Token, LexError>,
}

#[derive(Clone, Copy)]
pub(super) struct Input<'a, 'b> {
    pub(super) src: &'a [u8],
    pub(super) entry: Option<usize>,
    pub(super) ahead: Option<&'b Ahead>,
    pub(super) javascript: Option<SourceType>,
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

impl Ahead {
    pub(super) fn read(src: &[u8], pos: usize, mode: Mode) -> Self {
        Self {
            pos,
            mode,
            token: raw_scan(src, pos, Goal::Normal, mode),
        }
    }
}

fn same_mode(a: Mode, b: Mode) -> bool {
    matches!((a, b), (Mode::Ts, Mode::Ts) | (Mode::Tsx, Mode::Tsx))
}

fn copied(item: &Token) -> Token {
    Token {
        kind: item.kind,
        span: item.span,
        leading: join(Vec::with_capacity(item.leading.len()), &item.leading),
        goal: item.goal,
        flags: item.flags,
    }
}

fn known_scan(input: Input<'_, '_>, pos: usize, goal: Goal, mode: Mode) -> Result<Token, LexError> {
    if let Some(ahead) = input.ahead
        && ahead.pos == pos
        && matches!(goal, Goal::Normal)
        && same_mode(ahead.mode, mode)
        && let Ok(item) = &ahead.token
    {
        return Ok(copied(item));
    }
    raw_scan(input.src, pos, goal, mode)
}

impl Input<'_, '_> {
    pub(super) fn with_entry(self, pos: usize) -> Self {
        match self.entry {
            Some(_) => self,
            None => Self {
                src: self.src,
                entry: Some(pos),
                ahead: self.ahead,
                javascript: self.javascript,
            },
        }
    }
}

impl Reader {
    fn star(self, src: Input<'_, '_>, pos: usize) -> Option<Token> {
        if let Some(entry) = self.entry
            && entry < pos
            && let Ok(t) = known_scan(src, pos, Goal::Normal, self.mode)
            && t.kind == TokenKind::Star
            && t.preceding_line_break()
        {
            return Some(t);
        }
        None
    }

    pub(super) fn read(
        self,
        src: Input<'_, '_>,
        pos: usize,
        goal: Goal,
    ) -> Result<Packet, LexError> {
        let star = if matches!(goal, Goal::JsxChild) {
            None
        } else {
            self.star(src, pos)
        };
        let cursor = match &star {
            Some(t) => t.span.stop,
            None => pos,
        };
        let raw = known_scan(src, cursor, goal, self.mode)?;
        Ok(Packet { star, raw })
    }
}

pub(super) fn join(mut leading: Vec<Trivia>, raw: &[Trivia]) -> Vec<Trivia> {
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

pub(super) fn probe(input: Input<'_, '_>, pos: usize, mode: Mode) -> usize {
    let reader = Reader {
        mode,
        entry: input.entry,
    };
    match reader.star(input, pos) {
        Some(star) => star.span.stop,
        None => pos,
    }
}

pub(super) fn scan(
    input: Input<'_, '_>,
    pos: usize,
    goal: Goal,
    mode: Mode,
) -> Result<Token, LexError> {
    let reader = Reader {
        mode,
        entry: input.entry,
    };
    match reader.read(input, pos, goal) {
        Ok(packet) => Ok(logical(packet)),
        Err(e) => Err(e),
    }
}

fn replay(src: &[u8], mode: Mode, item: &Token) -> Option<Packet> {
    if item.leading.is_empty() {
        return None;
    }
    let pos = item.leading[0].span.start;
    let Ok(first) = raw_scan(src, pos, Goal::Normal, mode) else {
        return None;
    };
    if first.span.start >= item.span.start {
        return None;
    }
    let Ok(raw) = raw_scan(src, first.span.stop, item.goal, mode) else {
        return None;
    };
    Some(Packet {
        star: Some(first),
        raw,
    })
}

fn recover(src: &[u8], mode: Mode, item: &Token) -> Option<Packet> {
    if matches!(item.goal, Goal::JsxChild) {
        None
    } else {
        replay(src, mode, item)
    }
}

impl Packet {
    fn commit(self, log: &mut Trace, marks: (bool, bool)) -> Result<(), ParseError> {
        if let Some(t) = self.star {
            log.push(t)?;
        }
        log.push_slot(Slot {
            token: self.raw,
            left: marks.0,
            imported: marks.1,
            boundary: false,
        })
    }
}

fn append_item(src: &[u8], mode: Mode, log: &mut Trace, item: Slot) -> Result<(), ParseError> {
    match recover(src, mode, &item.token) {
        Some(packet) => packet.commit(log, (item.left, item.imported)),
        None => log.push_slot(item),
    }
}

fn append_tail(
    src: &[u8],
    mode: Mode,
    log: &mut Trace,
    mut tail: Vec<Slot>,
) -> Result<(), ParseError> {
    let mut i = 0;
    while i < tail.len() {
        append_item(src, mode, log, take_slot(&mut tail[i]))?;
        i += 1;
    }
    Ok(())
}

fn expand(src: &[u8], mode: Mode, log: &mut Trace, mut i: usize) -> Result<(), ParseError> {
    while let Some(item) = log.slot(i) {
        if let Some(head) = recover(src, mode, &item.token) {
            let marks = (item.left, item.imported);
            let tail = log.document_tail(i);
            head.commit(log, marks)?;
            return append_tail(src, mode, log, tail);
        }
        i += 1;
    }
    Ok(())
}

pub(super) fn finish(
    input: Input<'_, '_>,
    mode: Mode,
    log: &mut Trace,
    saved: usize,
) -> Result<(), ParseError> {
    match input.entry {
        Some(_) => Ok(()),
        None => expand(input.src, mode, log, saved),
    }
}

#[cfg(test)]
mod trace_tests {
    use super::{Goal, Input, Mode, TokenKind, Trace, finish, scan};

    fn push(input: Input<'_, '_>, log: &mut Trace, pos: usize, goal: Goal, mode: Mode) -> usize {
        let Ok(item) = scan(input, pos, goal, mode) else {
            panic!("expected a token")
        };
        let next = item.span.stop;
        assert!(log.push(item).is_ok());
        next
    }

    #[test]
    fn only_the_outer_return_restores_physical_stars() {
        let src = b":T\n* | U\r\n* V";
        for mode in [Mode::Ts, Mode::Tsx] {
            let outer = Input {
                src,
                entry: None,
                ahead: None,
                javascript: None,
            };
            let mut log = Trace::empty();
            let start = push(outer, &mut log, 0, Goal::Normal, mode);
            log.seal();
            let saved = log.checkpoint();
            let active = Input {
                src,
                entry: Some(start),
                ahead: None,
                javascript: None,
            };
            let after_t = push(active, &mut log, start, Goal::Normal, mode);
            let child = log.checkpoint();
            let after_bar = push(active, &mut log, after_t, Goal::Normal, mode);
            log.left();
            let after_u = push(active, &mut log, after_bar, Goal::Normal, mode);
            log.imported();
            let end = push(active, &mut log, after_u, Goal::TypeDelimiter, mode);
            log.left();
            log.imported();
            assert_eq!(end, src.len());
            assert!(finish(active, mode, &mut log, child).is_ok());
            assert_eq!(log.checkpoint(), 5);
            assert!(log.token(2).unwrap().preceding_line_break());
            assert!(log.token(4).unwrap().preceding_line_break());
            push(active, &mut log, end, Goal::Normal, mode);
            log.rewind(5);
            assert!(finish(outer, mode, &mut log, saved).is_ok());
            assert_eq!(log.checkpoint(), 7);
            assert!(log.slot(0).unwrap().boundary);
            for i in 1..7 {
                let slot = log.slot(i).unwrap();
                assert_eq!(slot.left, i == 3 || i == 6);
                assert_eq!(slot.imported, i == 4 || i == 6);
                assert!(!slot.boundary);
            }
            assert!(log.token(0).unwrap().kind == TokenKind::Colon);
            assert_eq!(log.token(1).unwrap().span.start, start);
            for (star, pos) in [(2, 3), (5, 10)] {
                let prefix = log.token(star).unwrap();
                assert!(prefix.kind == TokenKind::Star);
                assert!(prefix.preceding_line_break());
                assert!(matches!(prefix.goal, Goal::Normal));
                assert_eq!((prefix.span.start, prefix.span.stop), (pos, pos + 1));
                let actual = log.token(star + 1).unwrap();
                assert!(!actual.preceding_line_break());
                assert_eq!(actual.leading[0].span.start, pos + 1);
            }
            assert_eq!(log.token(4).unwrap().span.stop, after_u);
            assert!(matches!(log.token(6).unwrap().goal, Goal::TypeDelimiter));
            assert!(log.token(7).is_none());
            log.rewind(saved);
            log.rewind(7);
            assert_eq!(log.checkpoint(), saved);
            assert!(log.token(saved).is_none());
        }
    }

    #[test]
    fn replay_ignores_child_text_and_an_unsplit_star() {
        let src = b"T\n*= value";
        let outer = Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        };
        let active = Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let mut log = Trace::empty();
        let p = push(active, &mut log, 0, Goal::Normal, Mode::Tsx);
        let q = push(active, &mut log, p, Goal::TypeDelimiter, Mode::Tsx);
        assert!(finish(outer, Mode::Tsx, &mut log, 0).is_ok());
        assert_eq!(log.checkpoint(), 2);
        assert!(log.token(1).unwrap().kind == TokenKind::Star);
        assert!(matches!(log.token(1).unwrap().goal, Goal::TypeDelimiter));
        assert_eq!(q, 3);
        log.rewind(1);
        let end = push(active, &mut log, p, Goal::JsxChild, Mode::Tsx);
        assert_eq!(end, src.len());
        assert!(finish(outer, Mode::Tsx, &mut log, 1).is_ok());
        assert_eq!(log.checkpoint(), 2);
        assert!(log.token(1).unwrap().kind == TokenKind::JsxText);
        assert_eq!(log.token(1).unwrap().span.start, p);
    }

    #[test]
    fn replay_at_eof_keeps_the_prefix_and_trailing_trivia() {
        let src = b"T\n* U\n* ";
        let active = Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let outer = Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        };
        let mut log = Trace::empty();
        let p = push(active, &mut log, 0, Goal::Normal, Mode::Ts);
        let q = push(active, &mut log, p, Goal::Normal, Mode::Ts);
        let saved = log.checkpoint();
        assert_eq!(push(active, &mut log, q, Goal::Normal, Mode::Ts), src.len());
        assert!(finish(outer, Mode::Ts, &mut log, saved).is_ok());
        assert_eq!(log.checkpoint(), saved + 2);
        let kept = log.token(1).unwrap();
        assert!(kept.kind == TokenKind::Identifier);
        assert!(kept.preceding_line_break());
        assert_eq!(kept.span.stop, q);
        let star = log.token(saved).unwrap();
        assert!(star.kind == TokenKind::Star);
        assert_eq!((star.span.start, star.span.stop), (6, 7));
        let eof = log.token(saved + 1).unwrap();
        assert!(eof.kind == TokenKind::Eof);
        assert!(!eof.preceding_line_break());
        assert_eq!((eof.span.start, eof.span.stop), (src.len(), src.len()));
        assert_eq!(
            (eof.leading[0].span.start, eof.leading[0].span.stop),
            (7, 8)
        );
        let end = log.checkpoint();
        assert!(finish(outer, Mode::Ts, &mut log, end).is_ok());
        assert_eq!(log.checkpoint(), end);
    }
}
