use super::{Frame, Reply, Step, TypeFrame, annotation, failed, pending};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::parser::type_word::primitive_kind;
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    root: Request,
    saved: usize,
    pos: usize,
    dotted: bool,
}

fn valid(kind: TokenKind) -> bool {
    NameRole::GenericType.accepts(kind)
        || kind == TokenKind::PrivateIdentifier
        || kind == TokenKind::KwNew
        || (kind != TokenKind::KwVoid && primitive_kind(kind))
        || kind == TokenKind::Eof
}

fn ordinary(src: Input<'_, '_>, mode: Mode, q: Request, saved: usize) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !valid(item.kind) {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    Step::Call(
        Rule::Node(NodeRule::TypeReference),
        q,
        Frame::Cut(saved, q.pos),
    )
}

fn opener(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Dot | TokenKind::Less)
}

fn absent(state: &mut Parser, root: Request, cursor: usize) -> Step {
    match annotation::missing(state, root) {
        Step::Done(Ok(Value::Node(n))) => Step::Done(Ok(Value::At(n, cursor))),
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

fn arguments(head: Head) -> Step {
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArguments),
        Request {
            pos: head.pos,
            ..head.root
        },
        Frame::Types(Box::new(TypeFrame::AbsentArgs(head))),
    )
}

pub(super) fn after_arguments(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, _)) => absent(state, head.root, span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            if head.dotted {
                absent(state, head.root, head.pos)
            } else {
                ordinary(src, state.mode, head.root, head.saved)
            }
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn after_dot(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let first = match scan(src, head.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if first.preceding_line_break() {
        return absent(state, head.root, head.pos);
    }
    arguments(head)
}

pub(super) fn after_name(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => absent(state, head.root, n.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => after_dot(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn recover(src: Input<'_, '_>, state: &mut Parser, q: Request, saved: usize) -> Step {
    let first = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if first.kind != TokenKind::Dot {
        if first.preceding_line_break() {
            return ordinary(src, state.mode, q, saved);
        }
        return arguments(Head {
            root: q,
            saved,
            pos: q.pos,
            dotted: false,
        });
    }
    let pos = first.span.stop;
    if let Err(e) = state.log.push(first) {
        return failed(e);
    }
    let head = Head {
        root: q,
        saved,
        pos,
        dotted: true,
    };
    Step::Call(
        Rule::Node(NodeRule::TypeReference),
        Request { pos, ..q },
        Frame::Types(Box::new(TypeFrame::AbsentName(head))),
    )
}

fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    if q.context.type_probe {
        let first = match scan(src, q.pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if opener(first.kind) {
            return recover(src, state, q, saved);
        }
    }
    ordinary(src, state.mode, q, saved)
}

pub(super) fn after_function(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => start(src, state, q),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const PRIMARY: Rule = Rule::Node(NodeRule::PrimaryType);

    fn request(probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn ordinary_names_include_qualification_and_same_line_arguments() {
        for text in [" T", " number.member", " π.𐐀", " F<number>", " A.<string>"] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(false), PRIMARY)
            else {
                panic!("expected a type reference")
            };
            assert_eq!((n.span.start, n.span.stop), (1, text.len()));
            assert!(matches!(
                s.node(n.id).unwrap().kind,
                Kind::TypeReference(..)
            ));
        }
    }

    #[test]
    fn a_bad_lead_and_a_cut_name_report_different_offsets() {
        for (text, offset) in [(" .name", 1), (" <number>", 1), (" /*trivia*/", 0)] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(false), PRIMARY),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
        }
    }

    #[test]
    fn recovering_a_missing_name_advances_only_the_cursor() {
        for text in [" .", " .x", " .π.𐐀", " <number>", " .<string>"] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::At(n, cursor)) =
                probe_incremental(text.as_bytes(), &mut s, request(true), PRIMARY)
            else {
                panic!("expected a missing type name")
            };
            assert_eq!((n.span.start, n.span.stop, cursor), (0, 0, text.len()));
            assert!(matches!(
                s.node(n.id).unwrap().kind,
                Kind::MissingTypeReference
            ));
            assert_ne!(s.log.checkpoint(), 0);
        }
    }
}
