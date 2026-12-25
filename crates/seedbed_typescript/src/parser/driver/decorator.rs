use super::{Frame, Reply, Step, failed, missing_expression, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) struct Head {
    saved: usize,
    marker: Span,
    context: Context,
}

pub(super) fn expression(inner: Request) -> Step {
    let context = Context {
        decorator: true,
        permit_const_modifier: false,
        stop_at_static_block: false,
        ..inner.context
    };
    Step::Call(
        Rule::Node(NodeRule::LeftHandSide),
        Request { context, ..inner },
        Frame::Forward,
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::At {
        return failed(ParseError::Miss);
    }
    let head = Head {
        saved: state.log.checkpoint(),
        marker: item.span,
        context: inner.context,
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::DecoratorExpression),
        Request {
            pos: head.marker.stop,
            ..inner
        },
        Frame::Decorator(head),
    )
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(child)) => publish(
            state,
            Node {
                span: Span {
                    start: head.marker.start,
                    stop: child.span.stop,
                },
                context: head.context,
                kind: Kind::Decorator(child.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => {
            missing_expression(src, state, head.marker.stop)
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const DECORATOR: Rule = Rule::Node(NodeRule::Decorator);
    const EXPRESSION: Rule = Rule::Node(NodeRule::DecoratorExpression);

    fn request(pos: usize, depth: usize) -> Request {
        Request {
            pos,
            depth,
            context: Context {
                await_context: true,
                yield_context: true,
                allow_in: false,
                permit_const_modifier: true,
                stop_at_static_block: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn only_the_operand_enters_the_decorator_scope() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" @ns.d[x]";
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(0, 12), DECORATOR)
        else {
            panic!("expected a decorator")
        };
        let outer = state.node(p.id).unwrap();
        let Kind::Decorator(id) = outer.kind else {
            panic!("expected a decorator wrapper")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 6));
        assert!(!outer.context.decorator);
        assert!(outer.context.permit_const_modifier && outer.context.stop_at_static_block);
        let child = state.node(id).unwrap();
        assert!(matches!(child.kind, Kind::PropertyAccessExpression { .. }));
        assert_eq!((child.span.start, child.span.stop), (2, 6));
        let ctx = child.context;
        assert!(ctx.decorator && !ctx.permit_const_modifier && !ctx.stop_at_static_block);
        assert!(ctx.await_context && ctx.yield_context && !ctx.allow_in);
        assert_eq!(state.log.checkpoint(), 4);
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::At));
    }

    #[test]
    fn call_arguments_restore_bracket_access() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"d(v[k])[tail]";
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(0, 64), EXPRESSION)
        else {
            panic!("expected a call")
        };
        let call = state.node(p.id).unwrap();
        let Kind::CallExpression(_, ref args) = call.kind else {
            panic!("expected a call with one argument")
        };
        let arg = state.node(args.values[0]).unwrap();
        assert!(call.context.decorator && !arg.context.decorator && arg.context.allow_in);
        assert!(matches!(arg.kind, Kind::ElementAccessExpression(_, _)));
        assert_eq!(p.span.stop, 7);
        assert_eq!(state.log.checkpoint(), 7);
    }

    #[test]
    fn a_missing_operand_points_at_the_next_token_or_the_marker_end() {
        for (text, at) in [("@ /*z*/;", 7), ("@ /*z*/", 1), ("@await", 1)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, request(0, 12), DECORATOR),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn the_marker_precedes_operand_depth_and_lexical_errors() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" /*", &mut state, request(0, 1), DECORATOR),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
        assert!(matches!(
            probe_incremental(b"name", &mut state, request(0, 1), DECORATOR),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"@ /*", &mut state, request(0, 1), DECORATOR),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"@ /*", &mut state, request(0, 12), DECORATOR),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 4 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn a_pending_suffix_restores_the_prefix_before_the_marker() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"p @x(z => {class C{}})";
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, request(0, 1), name).is_ok());
        assert!(matches!(
            suspend_declaration(src, &mut state, request(1, 64), DECORATOR),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(state.log.token(1).is_none());
    }
}
