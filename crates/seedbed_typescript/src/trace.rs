use alloc::vec::Vec;

use crate::error::ParseError;
use crate::token::Token;

pub struct Trace {
    slots: Vec<Token>,
    live: usize,
}

impl Trace {
    #[must_use]
    pub fn empty() -> Self {
        Self {
            slots: Vec::new(),
            live: 0,
        }
    }

    #[must_use]
    pub fn checkpoint(&self) -> usize {
        self.live
    }

    pub fn rewind(&mut self, checkpoint: usize) {
        if checkpoint < self.live {
            self.live = checkpoint;
        }
    }

    pub fn push(&mut self, item: Token) -> Result<(), ParseError> {
        if self.live == usize::MAX {
            return Err(ParseError::TooLarge);
        }
        if self.live < self.slots.len() {
            self.slots[self.live] = item;
        } else {
            self.slots.push(item);
        }
        self.live += 1;
        Ok(())
    }

    #[must_use]
    pub fn token(&self, index: usize) -> Option<&Token> {
        if index < self.live {
            Some(&self.slots[index])
        } else {
            None
        }
    }
}

pub(crate) fn take_token(slot: &mut Token) -> Token {
    core::mem::replace(
        slot,
        Token {
            span: crate::text::Span { start: 0, stop: 0 },
            kind: crate::token::TokenKind::Eof,
            leading: Vec::new(),
            goal: crate::token::Goal::Normal,
            flags: crate::token::TokenFlags {
                fixed: false,
                braced: false,
            },
        },
    )
}

impl Trace {
    fn release(&mut self, end: usize, mut i: usize) -> Vec<Token> {
        let mut tail = Vec::new();
        while i < end {
            tail.push(take_token(&mut self.slots[i]));
            i += 1;
        }
        tail
    }

    pub(crate) fn document_tail(&mut self, cut: usize) -> Vec<Token> {
        if cut >= self.live {
            return Vec::new();
        }
        let end = self.live;
        self.rewind(cut);
        self.release(end, cut + 1)
    }
}

#[cfg(test)]
mod tests {
    use crate::Goal::{Normal, Regex};
    use crate::{Goal, Mode, TokenKind, Trace, TriviaKind, scan};

    fn append(trace: &mut Trace, pos: usize, goal: Goal) -> Option<usize> {
        let token = scan(b"f /x/g", pos, goal, Mode::Ts).ok()?;
        let stop = token.span.stop;
        trace.push(token).ok()?;
        Some(stop)
    }

    #[test]
    fn rewinding_replaces_division_with_a_single_regex() {
        let mut trace = Trace::empty();
        assert_eq!(trace.checkpoint(), 0);
        assert_eq!(append(&mut trace, 0, Normal), Some(1));
        let saved = trace.checkpoint();
        assert_eq!(saved, 1);
        for (pos, stop) in [(1, 3), (3, 4), (4, 5), (5, 6)] {
            assert_eq!(append(&mut trace, pos, Normal), Some(stop));
        }
        assert!(matches!(trace.token(1).unwrap().kind, TokenKind::Slash));
        let old_end = trace.checkpoint();
        assert_eq!(old_end, 5);
        trace.rewind(saved);
        assert_eq!(trace.checkpoint(), saved);
        for index in saved..old_end {
            assert!(trace.token(index).is_none());
        }
        assert_eq!(append(&mut trace, 1, Regex), Some(6));
        assert_eq!(append(&mut trace, 6, Normal), Some(6));
        trace.rewind(old_end);
        assert_eq!(trace.checkpoint(), 3);
        assert!(trace.token(3).is_none());
        assert!(trace.token(4).is_none());
        let first = trace.token(0).unwrap();
        assert!(matches!(first.kind, TokenKind::Identifier));
        assert!(matches!(first.goal, Normal));
        assert_eq!((first.span.start, first.span.stop), (0, 1));
        let re = trace.token(1).unwrap();
        assert!(matches!(re.kind, TokenKind::Regex));
        assert!(matches!(re.goal, Regex));
        assert_eq!((re.span.start, re.span.stop), (2, 6));
        assert_eq!(re.leading.len(), 1);
        let space = re.leading[0];
        assert!(matches!(space.kind, TriviaKind::Space));
        assert_eq!((space.span.start, space.span.stop), (1, 2));
        let eof = trace.token(2).unwrap();
        assert!(matches!(eof.kind, TokenKind::Eof));
        assert!(matches!(eof.goal, Normal));
        assert_eq!((eof.span.start, eof.span.stop), (6, 6));
    }
}
