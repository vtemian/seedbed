pub(crate) mod types;

use alloc::vec::Vec;

use crate::error::ParseError;
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::trace::Trace;
use crate::tree::{Arena, Items, Node, NodeId, NodeKind};

#[derive(Clone, Copy)]
pub struct Terminal {
    pub goal: Goal,
    pub kind: TokenKind,
}

#[must_use]
pub fn look_same_line(src: &[u8], pos: usize, mode: Mode, want: Terminal) -> bool {
    let Ok(item) = scan(src, pos, want.goal, mode) else {
        return false;
    };
    if item.kind == TokenKind::Eof {
        return false;
    }
    item.kind == want.kind && !item.preceding_line_break()
}

pub fn terminal(
    src: &[u8],
    log: &mut Trace,
    pos: usize,
    mode: Mode,
    want: Terminal,
) -> Result<Span, ParseError> {
    let item = match scan(src, pos, want.goal, mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Eof {
        return Err(ParseError::Miss);
    }
    if item.kind == want.kind {
        let span = item.span;
        log.push(item)?;
        Ok(span)
    } else {
        Err(ParseError::Miss)
    }
}

pub struct Parsed {
    pub id: NodeId,
    pub span: Span,
}

pub struct Delimited {
    pub span: Span,
    pub items: Items,
}

impl Delimited {
    #[expect(
        clippy::vec_init_then_push,
        reason = "vec! has no model in the Aeneas library"
    )]
    fn single(left: Span, right: Span, stop: usize, item: NodeId, trailing_comma: bool) -> Self {
        let mut values = Vec::new();
        values.push(item);
        Self {
            span: Span {
                start: left.start,
                stop: right.stop,
            },
            items: Items {
                span: Span {
                    start: left.stop,
                    stop,
                },
                values,
                trailing_comma,
            },
        }
    }
}

pub struct Parser {
    pub mode: Mode,
    pub log: Trace,
    pub arena: Arena,
}

impl Parser {
    #[must_use]
    pub fn empty(mode: Mode) -> Self {
        Self {
            mode,
            log: Trace::empty(),
            arena: Arena::empty(),
        }
    }

    pub fn node(&mut self, span: Span, kind: NodeKind) -> Result<Parsed, ParseError> {
        let id = self.arena.push(Node { span, kind })?;
        Ok(Parsed { id, span })
    }

    fn take(
        &mut self,
        src: &[u8],
        pos: usize,
        goal: Goal,
        kind: TokenKind,
    ) -> Result<Span, ParseError> {
        terminal(src, &mut self.log, pos, self.mode, Terminal { goal, kind })
    }

    pub fn ident(&mut self, src: &[u8], pos: usize) -> Result<Parsed, ParseError> {
        let word = Terminal {
            goal: Goal::Normal,
            kind: TokenKind::Identifier,
        };
        let mut result = terminal(src, &mut self.log, pos, self.mode, word);
        if matches!(result, Err(ParseError::Miss)) {
            let number = Terminal {
                goal: Goal::Normal,
                kind: TokenKind::KwNumber,
            };
            result = terminal(src, &mut self.log, pos, self.mode, number);
        }
        self.node(result?, NodeKind::Identifier)
    }

    fn finish<T>(&mut self, saved: usize, result: Result<T, ParseError>) -> Result<T, ParseError> {
        if matches!(result, Err(ParseError::Miss)) {
            self.log.rewind(saved);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::look_same_line;
    use crate::Goal::{JsxTag, Normal, TypeDelimiter};
    use crate::LexError::UnterminatedRegex;
    use crate::Mode::{Ts, Tsx};
    use crate::ParseError::{Lexical, Miss};
    use crate::TokenKind::{Eof, Identifier, Less, LessSlash, Regex};
    use crate::{Goal, Span, Terminal, TokenKind, Trace, TriviaKind, terminal};

    fn want(goal: Goal, kind: TokenKind) -> Terminal {
        Terminal { goal, kind }
    }

    #[test]
    fn same_line_lookahead_checks_all_trivia_from_the_offset() {
        let left = want(TypeDelimiter, Less);
        for mode in [Ts, Tsx] {
            assert!(look_same_line(b"\nx \t/*a*/ <", 2, mode, left));
            assert!(!look_same_line(b"x\n<", 1, mode, left));
            assert!(!look_same_line(b"x //a\r\n<", 1, mode, left));
            for ending in ["\r", "\n", "\r\n", "\u{2028}", "\u{2029}"] {
                let src = alloc::format!("x /*a{ending}b*/ /*c*/ <");
                assert!(!look_same_line(src.as_bytes(), 1, mode, left));
            }
        }
    }

    #[test]
    fn same_line_lookahead_uses_the_requested_goal_and_mode() {
        let left = want(TypeDelimiter, Less);
        assert!(look_same_line(b"<//", 0, Ts, left));
        assert!(!look_same_line(b"<//", 0, Tsx, left));
        assert!(look_same_line(b"<//", 0, Tsx, want(JsxTag, LessSlash)));
        assert!(look_same_line(b"/x/", 0, Ts, want(Goal::Regex, Regex)));
        assert!(!look_same_line(b"/x/", 0, Ts, want(Normal, Regex)));
    }

    #[test]
    fn same_line_lookahead_refuses_eof_and_lexical_errors() {
        let left = want(TypeDelimiter, Less);
        for mode in [Ts, Tsx] {
            assert!(!look_same_line(b" /*a*/", 0, mode, want(Normal, Eof)));
            assert!(!look_same_line(b"<", usize::MAX, mode, left));
            assert!(!look_same_line(b" /*<", 0, mode, left));
            assert!(!look_same_line(b"@", 0, mode, left));
            assert!(!look_same_line(b"/x", 0, mode, want(Goal::Regex, Regex)));
        }
    }

    #[test]
    fn regex_goal_preserves_the_prefix_on_mismatch_and_error() {
        let src = b"f /bad";
        let mut log = Trace::empty();
        let first = terminal(src, &mut log, 0, Ts, want(Normal, Identifier));
        assert!(matches!(first, Ok(Span { start: 0, stop: 1 })));
        let slash = terminal(src, &mut log, 1, Ts, want(Normal, Regex));
        assert!(matches!(slash, Err(Miss)));
        assert_eq!(log.checkpoint(), 1);
        let re = terminal(src, &mut log, 1, Ts, want(Goal::Regex, Regex));
        assert!(matches!(re, Err(Lexical(UnterminatedRegex { offset: 2 }))));
        assert_eq!(log.checkpoint(), 1);
        assert!(log.token(1).is_none());
        let prefix = log.token(0).unwrap();
        assert!(matches!(prefix.kind, Identifier));
        assert_eq!((prefix.span.start, prefix.span.stop), (0, 1));
    }

    #[test]
    fn angle_depends_on_mode_and_eof_never_matches() {
        let src = b" <//tail";
        let mut log = Trace::empty();
        let miss = terminal(src, &mut log, 0, Tsx, want(TypeDelimiter, Less));
        assert!(matches!(miss, Err(Miss)));
        assert_eq!(log.checkpoint(), 0);
        let tag = terminal(src, &mut log, 0, Tsx, want(JsxTag, LessSlash));
        assert!(matches!(tag, Ok(Span { start: 1, stop: 3 })));
        assert_eq!(log.checkpoint(), 1);
        let item = log.token(0).unwrap();
        assert!(matches!(item.kind, LessSlash));
        assert!(matches!(item.goal, JsxTag));
        assert_eq!(item.leading.len(), 1);
        assert!(matches!(item.leading[0].kind, TriviaKind::Space));
        let space = item.leading[0].span;
        assert_eq!((space.start, space.stop), (0, 1));
        let mut ts = Trace::empty();
        let left = terminal(src, &mut ts, 0, Ts, want(TypeDelimiter, Less));
        assert!(matches!(left, Ok(Span { start: 1, stop: 2 })));
        let eof = terminal(src, &mut ts, 2, Ts, want(Normal, Eof));
        assert!(matches!(eof, Err(Miss)));
        assert_eq!(ts.checkpoint(), 1);
        assert!(ts.token(1).is_none());
        assert!(matches!(ts.token(0).unwrap().goal, TypeDelimiter));
    }
}
