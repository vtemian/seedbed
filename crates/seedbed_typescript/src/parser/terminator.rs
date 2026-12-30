use crate::error::ParseError;
use crate::parser::full::{Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub enum Insertion {
    Eof,
    CloseBrace,
    LineBreak,
    DoWhile,
}

#[derive(Clone, Copy)]
pub enum Terminator {
    Written(Span),
    Inserted(usize, Insertion),
}

fn written(state: &mut Parser, item: Token) -> Result<Terminator, ParseError> {
    let span = item.span;
    state.log.push(item)?;
    Ok(Terminator::Written(span))
}

fn automatic(pos: usize, item: &Token) -> Result<Terminator, ParseError> {
    if item.kind == TokenKind::Semicolon {
        Err(ParseError::Miss)
    } else if item.kind == TokenKind::Eof {
        Ok(Terminator::Inserted(pos, Insertion::Eof))
    } else if item.kind == TokenKind::RightBrace {
        Ok(Terminator::Inserted(pos, Insertion::CloseBrace))
    } else if item.preceding_line_break() {
        Ok(Terminator::Inserted(pos, Insertion::LineBreak))
    } else {
        Err(ParseError::Miss)
    }
}

pub(super) fn terminator(
    state: &mut Parser,
    pos: usize,
    depth: usize,
    item: Token,
) -> Result<Terminator, ParseError> {
    if depth == 0 {
        Err(ParseError::Exhausted)
    } else if item.kind == TokenKind::Semicolon {
        written(state, item)
    } else if depth == 1 {
        Err(ParseError::Exhausted)
    } else {
        automatic(pos, &item)
    }
}

pub(super) fn read_automatic_semicolon(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    automatic(request.pos, &item)
}

pub(super) fn read_for_separator(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Semicolon {
        written(state, item)
    } else {
        Err(ParseError::Miss)
    }
}

pub(super) fn read_terminator(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    terminator(state, request.pos, request.depth, item)
}

pub(super) fn read_do_while_terminator(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match read_terminator(src, state, inner) {
        Err(ParseError::Miss) => Ok(Terminator::Inserted(request.pos, Insertion::DoWhile)),
        result => result,
    }
}

pub(super) fn read_type_member_terminator(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Comma {
        written(state, item)
    } else {
        terminator(state, request.pos, request.depth - 1, item)
    }
}

pub fn parse_automatic_semicolon(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    read_automatic_semicolon(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

pub fn parse_for_separator(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    read_for_separator(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

pub fn parse_terminator(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    read_terminator(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

pub fn parse_do_while_terminator(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    read_do_while_terminator(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

pub fn parse_type_member_terminator(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Terminator, ParseError> {
    read_type_member_terminator(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

#[cfg(test)]
mod tests {
    use super::{
        Insertion, Terminator, parse_automatic_semicolon, parse_do_while_terminator,
        parse_for_separator, parse_terminator, parse_type_member_terminator,
    };
    use crate::full::{Context, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError, Span, TokenKind};

    fn request(depth: usize) -> Request {
        Request {
            pos: 1,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn only_a_written_separator_commits_the_star_prefixed_read() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let name = super::Input {
                src: b"x\n* next",
                entry: Some(0),
                ahead: None,
                javascript: None,
            };
            assert!(matches!(
                super::read_terminator(name, &mut state, request(2)),
                Ok(Terminator::Inserted(1, Insertion::LineBreak))
            ));
            let semi = super::Input {
                src: b"x\n* ;",
                entry: Some(0),
                ahead: None,
                javascript: None,
            };
            assert!(matches!(
                super::read_automatic_semicolon(semi, &mut state, request(1)),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 0);
            assert!(matches!(
                super::read_for_separator(semi, &mut state, request(1)),
                Ok(Terminator::Written(Span { start: 4, stop: 5 }))
            ));
            let token = state.log.token(0).unwrap();
            assert!(token.preceding_line_break());
            assert_eq!(token.leading.len(), 2);
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn insertion_leaves_leading_trivia_for_the_next_token() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_automatic_semicolon(b"x\n;", &mut state, request(1)),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            parse_automatic_semicolon(b"x\n ", &mut state, request(1)),
            Ok(Terminator::Inserted(1, Insertion::Eof))
        ));
        assert!(matches!(
            parse_terminator(b"x\n}", &mut state, request(2)),
            Ok(Terminator::Inserted(1, Insertion::CloseBrace))
        ));
        assert!(matches!(
            parse_type_member_terminator(b"x/*\n*/y", &mut state, request(3)),
            Ok(Terminator::Inserted(1, Insertion::LineBreak))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn written_separators_take_priority_over_line_breaks() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_type_member_terminator(b"x\n,", &mut state, request(1)),
            Ok(Terminator::Written(Span { start: 2, stop: 3 }))
        ));
        assert!(matches!(
            parse_for_separator(b"x\n;", &mut state, request(1)),
            Ok(Terminator::Written(Span { start: 2, stop: 3 }))
        ));
        for src in [b"x".as_slice(), b"x\n}", b"x\n,", b"x\ny"] {
            assert!(matches!(
                parse_for_separator(src, &mut state, request(1)),
                Err(ParseError::Miss)
            ));
        }
        assert_eq!(state.log.checkpoint(), 2);
        let comma = state.log.token(0).unwrap();
        assert!(matches!(comma.kind, TokenKind::Comma));
        assert!(matches!(comma.goal, Goal::Normal));
        assert!(comma.preceding_line_break());
        assert!(matches!(
            state.log.token(1).unwrap().kind,
            TokenKind::Semicolon
        ));
    }

    #[test]
    fn do_while_allows_a_same_line_omission_only_after_a_miss() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_do_while_terminator(b") y", &mut state, request(3)),
            Ok(Terminator::Inserted(1, Insertion::DoWhile))
        ));
        assert!(matches!(
            parse_do_while_terminator(b")\ny", &mut state, request(3)),
            Ok(Terminator::Inserted(1, Insertion::LineBreak))
        ));
        assert!(matches!(
            parse_do_while_terminator(b") y", &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_do_while_terminator(b")/*", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_do_while_terminator(b")/*", &mut state, request(2)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 3
            }))
        ));
        assert!(matches!(
            parse_do_while_terminator(b");", &mut state, request(2)),
            Ok(Terminator::Written(Span { start: 1, stop: 2 }))
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn type_member_scans_before_spending_depth_on_the_semicolon() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_type_member_terminator(b"x/*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 3
            }))
        ));
        assert!(matches!(
            parse_type_member_terminator(b"x;", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_type_member_terminator(b"x\n", &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_type_member_terminator(b"x;", &mut state, request(2)),
            Ok(Terminator::Written(Span { start: 1, stop: 2 }))
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }
}
