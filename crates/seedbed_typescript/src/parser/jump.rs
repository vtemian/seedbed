use crate::error::ParseError;
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::read_label_identifier;
use crate::parser::reader::{Input, scan};
use crate::parser::terminator::{Terminator, terminator};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

pub(super) fn read_checked_stop(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<usize, ParseError> {
    let next = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let offset = next.span.start;
    match terminator(state, request.pos, request.depth, next) {
        Ok(Terminator::Written(span)) => Ok(span.stop),
        Ok(Terminator::Inserted(pos, _)) => Ok(pos),
        Err(ParseError::Miss) => {
            if request.context.type_probe {
                Ok(request.pos)
            } else {
                Err(ParseError::SyntaxError { offset })
            }
        }
        Err(e) => Err(e),
    }
}

pub(super) fn ends_statement(item: &Token) -> bool {
    item.kind == TokenKind::Semicolon
        || item.kind == TokenKind::Eof
        || item.kind == TokenKind::RightBrace
        || item.preceding_line_break()
}

fn jump_value(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    keyword: TokenKind,
) -> Result<Option<Parsed>, ParseError> {
    if keyword == TokenKind::KwDebugger {
        return Ok(None);
    }
    let next = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if ends_statement(&next) {
        return Ok(None);
    }
    match read_label_identifier(src, state, request) {
        Ok(label) => Ok(Some(label)),
        Err(ParseError::Miss) => Ok(None),
        Err(e) => Err(e),
    }
}

fn jump(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    keyword: TokenKind,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let word = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if word.kind != keyword {
        return Err(ParseError::Miss);
    }
    if invalid_escape(request.context, word.flags) {
        return Err(ParseError::SyntaxError {
            offset: word.span.start,
        });
    }
    let start = word.span.start;
    let inner = Request {
        pos: word.span.stop,
        depth: request.depth - 1,
        ..request
    };
    state.log.push(word)?;
    let value = jump_value(src, state, inner, keyword)?;
    let (pos, label) = match value {
        Some(name) => (name.span.stop, Some(name.id)),
        None => (inner.pos, None),
    };
    let stop = read_checked_stop(src, state, Request { pos, ..inner })?;
    let kind = if keyword == TokenKind::KwBreak {
        Kind::BreakStatement(label)
    } else if keyword == TokenKind::KwContinue {
        Kind::ContinueStatement(label)
    } else {
        Kind::DebuggerStatement
    };
    state.push(Node {
        span: Span { start, stop },
        context: request.context,
        kind,
    })
}

pub(super) fn read_break_statement(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    jump(src, state, request, TokenKind::KwBreak)
}

pub(super) fn read_continue_statement(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    jump(src, state, request, TokenKind::KwContinue)
}

pub(super) fn read_debugger_statement(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    jump(src, state, request, TokenKind::KwDebugger)
}

pub fn parse_break_statement(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_break_statement(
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

pub fn parse_continue_statement(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_continue_statement(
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

pub fn parse_debugger_statement(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_debugger_statement(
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
    use super::{parse_break_statement, parse_continue_statement, parse_debugger_statement};
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn a_written_semicolon_belongs_to_the_statement_even_across_a_line_break() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(2);
        q.context.ambient = true;
        let Ok(node) = parse_break_statement(b" break label /*\n*/ ; next", &mut state, q) else {
            panic!("expected labelled break")
        };
        assert_eq!((node.span.start, node.span.stop), (1, 20));
        let Kind::BreakStatement(Some(id)) = state.node(node.id).unwrap().kind else {
            panic!("expected break label")
        };
        let label = state.node(id).unwrap();
        assert_eq!((label.span.start, label.span.stop), (7, 12));
        assert!(label.context.ambient && matches!(label.kind, Kind::Identifier));
        assert_eq!(state.log.checkpoint(), 3);
        let end = state.log.token(2).unwrap();
        assert!(matches!(end.kind, TokenKind::Semicolon));
        assert!(matches!(end.goal, Goal::Normal));
        assert!(end.preceding_line_break());
    }

    #[test]
    fn implicit_stops_preserve_trailing_trivia() {
        let mut state = Parser::empty(Mode::Ts);
        let q = request(3);
        let Ok(node) = parse_continue_statement(b"continue outer }", &mut state, q) else {
            panic!("expected labelled continue")
        };
        assert_eq!(node.span.stop, 14);
        let Kind::ContinueStatement(Some(id)) = state.node(node.id).unwrap().kind else {
            panic!("expected continue label")
        };
        assert_eq!(state.node(id).unwrap().span.stop, node.span.stop);
        assert_eq!(state.log.checkpoint(), 2);
        let Ok(node) = parse_break_statement(b"break /*\n*/ outer;", &mut state, q) else {
            panic!("expected line break insertion")
        };
        assert_eq!(node.span.stop, 5);
        assert!(matches!(
            state.node(node.id).unwrap().kind,
            Kind::BreakStatement(None)
        ));
        let Ok(node) = parse_debugger_statement(b" debugger /*tail*/", &mut state, q) else {
            panic!("expected eof insertion")
        };
        assert_eq!((node.span.start, node.span.stop), (1, 9));
        assert!(matches!(
            state.node(node.id).unwrap().kind,
            Kind::DebuggerStatement
        ));
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn label_restrictions_and_missing_terminators_point_to_the_next_token() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(3);
        assert!(parse_break_statement(b"break await;", &mut state, q).is_ok());
        q.context.await_context = true;
        assert!(matches!(
            parse_break_statement(b"break await;", &mut state, q),
            Err(ParseError::SyntaxError { offset: 6 })
        ));
        q.context.yield_context = true;
        assert!(matches!(
            parse_continue_statement(b"continue yield;", &mut state, q),
            Err(ParseError::SyntaxError { offset: 9 })
        ));
        assert!(matches!(
            parse_break_statement(b"break out x;", &mut state, q),
            Err(ParseError::SyntaxError { offset: 10 })
        ));
        assert!(matches!(
            parse_debugger_statement(b"debugger x;", &mut state, q),
            Err(ParseError::SyntaxError { offset: 9 })
        ));
    }

    #[test]
    fn type_probes_defer_keyword_escapes_and_allow_absent_terminators() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(3);
        let src = br" br\u0065ak +";
        assert!(matches!(
            parse_continue_statement(src, &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            parse_break_statement(src, &mut state, q),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert_eq!(state.log.checkpoint(), 0);
        q.context.type_probe = true;
        let Ok(node) = parse_break_statement(src, &mut state, q) else {
            panic!("expected speculative break")
        };
        assert_eq!((node.span.start, node.span.stop), (1, 11));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn lookahead_scans_before_spending_child_depth() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_continue_statement(b"/*", &mut state, request(0)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_break_statement(b"break /*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 8
            }))
        ));
        assert!(matches!(
            parse_debugger_statement(b"debugger /*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 11
            }))
        ));
        assert!(matches!(
            parse_continue_statement(b"continue label;", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_debugger_statement(b"debugger;", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_break_statement(b"break", &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
    }

    fn active(src: &[u8]) -> super::Input<'_, '_> {
        super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        }
    }

    #[test]
    fn active_jumps_keep_label_and_terminator_boundaries() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(3);
            q.pos = 1;
            let Ok(node) =
                super::read_break_statement(active(b"X\n* break\n* label"), &mut state, q)
            else {
                panic!("expected inserted semicolon")
            };
            assert_eq!((node.span.start, node.span.stop), (4, 9));
            assert!(matches!(
                state.node(node.id).unwrap().kind,
                Kind::BreakStatement(None)
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let src = b"X\n* continue loop\n* ;";
            let Ok(node) = super::read_continue_statement(active(src), &mut state, q) else {
                panic!("expected labelled continue with a semicolon")
            };
            assert_eq!((node.span.start, node.span.stop), (4, src.len()));
            assert!(matches!(
                state.node(node.id).unwrap().kind,
                Kind::ContinueStatement(Some(_))
            ));
            assert_eq!(state.log.checkpoint(), 4);
            let semi = state.log.token(3).unwrap();
            assert!(semi.kind == TokenKind::Semicolon);
            assert!(semi.preceding_line_break());
            let Ok(node) =
                super::read_debugger_statement(active(b"X\n* debugger\n* x"), &mut state, q)
            else {
                panic!("expected debugger with implicit termination")
            };
            assert_eq!(node.span.stop, 12);
            assert_eq!(state.log.checkpoint(), 5);
        }
    }
}
