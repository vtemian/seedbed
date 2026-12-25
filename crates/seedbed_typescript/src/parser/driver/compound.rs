use super::list::{self, Head};
use super::{
    Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish, type_ahead, type_close,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{ItemsRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Form {
    Tuple,
    Literal,
}

fn opening(form: Form) -> TokenKind {
    match form {
        Form::Tuple => TokenKind::LeftBracket,
        Form::Literal => TokenKind::LeftBrace,
    }
}

fn closing(form: Form) -> TokenKind {
    match form {
        Form::Tuple => TokenKind::RightBracket,
        Form::Literal => TokenKind::RightBrace,
    }
}

fn kind(form: Form, items: Items) -> Kind {
    match form {
        Form::Tuple => Kind::TupleType(items),
        Form::Literal => Kind::TypeLiteral(items),
    }
}

fn emit(state: &mut Parser, form: Form, context: Context, span: Span, items: Items) -> Step {
    publish(
        state,
        Node {
            span,
            context,
            kind: kind(form, items),
        },
    )
}

fn close(
    src: Input<'_, '_>,
    state: &mut Parser,
    shape: (Form, Context),
    start: usize,
    items: Items,
) -> Step {
    let (form, context) = shape;
    let stop = match type_close::read(
        src,
        state,
        items.span.stop,
        closing(form),
        context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    emit(state, form, context, Span { start, stop }, items)
}

fn tuple(src: Input<'_, '_>, state: &mut Parser, mut head: Head) -> Step {
    loop {
        let pos = head.items.span.stop;
        let token = match scan(src, pos, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if token.kind != TokenKind::Comma {
            if type_ahead::ahead(src, state.mode, head.context, &token) {
                let child = Request {
                    pos,
                    depth: head.depth,
                    context: head.context,
                };
                return Step::Call(
                    Rule::Node(NodeRule::TupleElement),
                    child,
                    Frame::Types(Box::new(TypeFrame::TupleItem(head))),
                );
            }
            return close(
                src,
                state,
                (Form::Tuple, head.context),
                head.start,
                head.items,
            );
        }
        if !head.context.type_probe {
            return failed(ParseError::SyntaxError {
                offset: token.span.start,
            });
        }
        let missing = Node {
            span: Span {
                start: pos,
                stop: pos,
            },
            context: head.context,
            kind: Kind::MissingTypeReference,
        };
        let parsed = match state.push(missing) {
            Ok(p) => p,
            Err(e) => return failed(e),
        };
        let stop = token.span.stop;
        if let Err(e) = state.log.push(token) {
            return failed(e);
        }
        head = list::append(head, parsed, stop, true);
    }
}

pub(super) fn after_item(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    let value = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => item,
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            return close(
                src,
                state,
                (Form::Tuple, head.context),
                head.start,
                head.items,
            );
        }
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let next = match list::comma_at(src, state, head, value.node, value.stop) {
        Ok(next) => next,
        Err(e) => return failed(e),
    };
    if next.items.trailing_comma || next.context.type_probe {
        tuple(src, state, next)
    } else {
        close(
            src,
            state,
            (Form::Tuple, next.context),
            next.start,
            next.items,
        )
    }
}

pub(super) fn members(
    src: Input<'_, '_>,
    state: &mut Parser,
    open: (usize, Span),
    context: Context,
    reply: Reply,
) -> Step {
    let (saved, left) = open;
    match reply {
        Ok(Value::Items(items)) => close(src, state, (Form::Literal, context), left.start, items),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: left.stop })
        }
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request, form: Form) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != opening(form) {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let span = left.span;
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    match form {
        Form::Tuple => tuple(src, state, list::begin(saved, inner, span)),
        Form::Literal => Step::Call(
            Rule::Items(ItemsRule::TypeMemberList),
            Request {
                pos: span.stop,
                ..inner
            },
            Frame::Types(Box::new(TypeFrame::TypeLiteral(saved, span, inner.context))),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{ItemsRule, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const TUPLE: Rule = Rule::Node(NodeRule::TupleType);
    const LITERAL: Rule = Rule::Node(NodeRule::TypeLiteral);

    fn request(depth: usize, type_probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn tuple_elements_and_closing_token_have_independent_depth() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"[]", &mut state, request(0, false), TUPLE),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let Ok(Value::Node(p)) =
            probe_incremental(b" [  ]rest", &mut state, request(1, false), TUPLE)
        else {
            panic!("expected an empty tuple")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 5));
        let Kind::TupleType(ref items) = state.node(p.id).unwrap().kind else {
            panic!("expected a tuple type")
        };
        assert_eq!((items.span.start, items.span.stop), (2, 2));
        assert!(items.values.is_empty() && !items.trailing_comma);
        assert_eq!(state.log.checkpoint(), 2);
        for src in ["[T]", "[-1]", "[(T)]", "[...", "[{"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1, false), TUPLE),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn probe_commas_leave_zero_width_references_before_trivia() {
        for (src, end, tokens) in [("[ , , ]", 7, 4), ("[ , , >", 5, 3)] {
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) =
                probe_incremental(src.as_bytes(), &mut state, request(1, true), TUPLE)
            else {
                panic!("expected a tuple for {src}")
            };
            assert_eq!((p.span.start, p.span.stop), (0, end));
            let Kind::TupleType(ref items) = state.node(p.id).unwrap().kind else {
                panic!("expected a tuple type")
            };
            assert_eq!((items.span.start, items.span.stop), (1, 5));
            assert!(items.trailing_comma);
            assert_eq!(items.values.len(), 2);
            for (&id, pos) in items.values.iter().zip([1, 3]) {
                let hole = state.node(id).unwrap();
                assert!(matches!(hole.kind, Kind::MissingTypeReference));
                assert!(hole.context.type_probe && !hole.context.allow_conditional_type);
                assert_eq!((hole.span.start, hole.span.stop), (pos, pos));
            }
            assert_eq!(state.log.checkpoint(), tokens);
            assert!(matches!(state.log.token(2).unwrap().kind, TokenKind::Comma));
        }
    }

    #[test]
    fn errors_keep_offsets_and_precede_unnecessary_child_calls() {
        for (src, rule) in [("{}", TUPLE), ("[]", LITERAL)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1, false), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
        for src in ["[  ,", "[  -x", "[  )", "[  "] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1, false), TUPLE),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 3 }))
            ));
        }
        for probe in [false, true] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"[/*", &mut state, request(1, probe), TUPLE),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 3 }
                )))
            ));
        }
    }

    #[test]
    fn pending_children_restore_the_prior_prefix() {
        for (src, rule) in [
            ("x{ get x(){class C{}} }", LITERAL),
            ("x[{get x(){class C{}}}]", TUPLE),
            ("x[, number, {get x(){class C{}}}]", TUPLE),
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(1, false), name).is_ok());
            let mut q = request(64, true);
            q.pos = 1;
            let result = suspend_declaration(src, &mut state, q, rule);
            assert!(matches!(
                result,
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn a_member_miss_is_cut_at_the_opening_brace() {
        let src = b" { /*";
        let mut state = Parser::empty(Mode::Tsx);
        let Step::Call(Rule::Items(ItemsRule::TypeMemberList), _, frame) =
            enter(src, &mut state, request(4, true), LITERAL)
        else {
            panic!("expected a member list")
        };
        assert!(matches!(
            resume(
                src,
                &mut state,
                frame,
                Err(StageError::Parse(ParseError::Miss))
            ),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 2
            })))
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn literal_members_are_read_before_any_close_lookahead() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"{/*", &mut state, request(1, true), LITERAL),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        for (src, probe, end, tokens) in [(" { }", false, 4, 2), (" { )", true, 2, 1)] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let Step::Call(Rule::Items(ItemsRule::TypeMemberList), child, frame) =
                enter(src, &mut state, request(3, probe), LITERAL)
            else {
                panic!("expected a member list")
            };
            assert_eq!((child.pos, child.depth), (2, 2));
            assert_eq!(child.context.type_probe, probe);
            assert!(!child.context.allow_conditional_type);
            let list = Rule::Items(ItemsRule::TypeMemberList);
            let reply = probe_incremental(src, &mut state, child, list);
            let Step::Done(Ok(Value::Node(p))) = resume(src, &mut state, frame, reply) else {
                panic!("expected a type literal")
            };
            assert_eq!((p.span.start, p.span.stop), (1, end));
            assert!(matches!(
                state.node(p.id).unwrap().kind,
                Kind::TypeLiteral(_)
            ));
            assert_eq!(state.log.checkpoint(), tokens);
        }
    }
}
