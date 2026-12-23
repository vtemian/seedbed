use super::{Frame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, JsxEntry, Kind, Node, NodeId, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

pub(super) struct Head {
    saved: usize,
    context: Context,
    span: Span,
    operator: TokenKind,
}

fn begin_prefix(
    state: &mut Parser,
    inner: Request,
    item: Token,
    target: NodeRule,
    ctx: Context,
) -> Step {
    let head = Head {
        saved: state.log.checkpoint(),
        context: inner.context,
        span: item.span,
        operator: item.kind,
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    let child = Request {
        pos: head.span.stop,
        depth: inner.depth,
        context: ctx,
    };
    Step::Call(Rule::Node(target), child, Frame::UnaryOperand(head))
}

fn prefix_kind(operator: TokenKind, operand: NodeId) -> Kind {
    if operator == TokenKind::KwAwait {
        Kind::AwaitExpression(operand)
    } else if operator == TokenKind::KwDelete {
        Kind::DeleteExpression(operand)
    } else if operator == TokenKind::KwTypeof {
        Kind::TypeOfExpression(operand)
    } else if operator == TokenKind::KwVoid {
        Kind::VoidExpression(operand)
    } else {
        Kind::PrefixUnaryExpression { operator, operand }
    }
}

pub(super) fn finish(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(value)) => publish(
            state,
            Node {
                span: Span {
                    start: head.span.start,
                    stop: value.span.stop,
                },
                context: head.context,
                kind: prefix_kind(head.operator, value.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.span.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn fallback(inner: Request, jsx: bool) -> Step {
    let target = if jsx {
        NodeRule::JsxFragment
    } else {
        NodeRule::UpdateExpression
    };
    let context = Context {
        jsx_entry: JsxEntry::Expression,
        ..inner.context
    };
    Step::Call(
        Rule::Node(target),
        Request { context, ..inner },
        Frame::Forward,
    )
}

fn jsx_ahead(src: &[u8], mode: Mode, pos: usize) -> bool {
    let item = match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(_) => return false,
    };
    if NameRole::Property.accepts(item.kind) {
        return true;
    }
    match scan(src, pos, Goal::JsxTag, mode) {
        Ok(t) => t.kind == TokenKind::Greater,
        Err(_) => false,
    }
}

fn update_op(kind: TokenKind) -> bool {
    kind == TokenKind::Increment || kind == TokenKind::Decrement
}

pub(super) fn update(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if update_op(item.kind) {
        return begin_prefix(state, inner, item, NodeRule::LeftHandSide, inner.context);
    }
    if matches!(state.mode, Mode::Tsx)
        && item.kind == TokenKind::Less
        && jsx_ahead(src, state.mode, item.span.stop)
    {
        return fallback(inner, true);
    }
    Step::Call(
        Rule::Node(NodeRule::LeftHandSide),
        inner,
        Frame::UpdateOperand(inner.context),
    )
}

pub(super) fn postfix(src: &[u8], state: &mut Parser, context: Context, reply: Reply) -> Step {
    let value = match reply {
        Ok(Value::Node(value)) => value,
        other => return Step::Done(other),
    };
    let item = match scan(src, value.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.preceding_line_break() || !update_op(item.kind) {
        return Step::Done(Ok(Value::Node(value)));
    }
    let stop = item.span.stop;
    let operator = item.kind;
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    publish(
        state,
        Node {
            span: Span {
                start: value.span.start,
                stop,
            },
            context,
            kind: Kind::PostfixUnaryExpression {
                operator,
                operand: value.id,
            },
        },
    )
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, JsxEntry, Kind, Parsed, Parser, Request, StageError, Value};
    use crate::{AccessRule, Mode, NodeRule, ParseError, Rule, TokenKind};

    const UPDATE: Rule = Rule::Node(NodeRule::UpdateExpression);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                jsx_entry: JsxEntry::Attribute,
                decorator: true,
                allow_in: false,
                ..Context::root()
            },
        }
    }

    fn parsed(src: &[u8], state: &mut Parser, q: Request, rule: Rule) -> Parsed {
        let Ok(Value::Node(item)) = probe_incremental(src, state, q, rule) else {
            panic!("expected an expression")
        };
        item
    }

    #[test]
    fn updates_choose_one_side_and_only_postfix_checks_line_breaks() {
        let mut state = Parser::empty(Mode::Ts);
        let item = parsed(b" ++\nx--", &mut state, request(8), UPDATE);
        let root = state.node(item.id).unwrap();
        let Kind::PrefixUnaryExpression { operator, operand } = root.kind else {
            panic!("expected a prefix")
        };
        assert!(operator == TokenKind::Increment);
        assert_eq!((root.span.start, root.span.stop), (1, 5));
        assert!(matches!(
            state.node(operand).unwrap().context.jsx_entry,
            JsxEntry::Attribute
        ));
        assert_eq!(state.log.checkpoint(), 2);

        let mut state = Parser::empty(Mode::Ts);
        let item = parsed(b"x/*ok*/--++", &mut state, request(8), UPDATE);
        let root = state.node(item.id).unwrap();
        let Kind::PostfixUnaryExpression { operator, operand } = root.kind else {
            panic!("expected a postfix")
        };
        assert!(operator == TokenKind::Decrement);
        assert_eq!((root.span.start, root.span.stop), (0, 9));
        let left = state.node(operand).unwrap();
        assert!(matches!(left.context.jsx_entry, JsxEntry::Attribute));
        assert_eq!(left.span.stop, 1);
        assert_eq!(state.log.checkpoint(), 2);
        for src in ["x\n++", "x/*\r*/--", "x\u{2028}++", "x\u{2029}--"] {
            let mut state = Parser::empty(Mode::Ts);
            let item = parsed(src.as_bytes(), &mut state, request(8), UPDATE);
            assert_eq!(item.span.stop, 1);
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn cuts_blame_the_end_of_the_operator_before_trivia() {
        for (src, rule, expected) in [("++   -x", UPDATE, 2), ("-- ;", UPDATE, 2)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(10), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
            ));
        }
    }

    #[test]
    fn pending_prefix_operands_restore_the_incoming_log() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"p ++x?.y";
        let name = Rule::Node(NodeRule::IdentifierReference);
        let _ = parsed(src, &mut state, request(1), name);
        let mut q = request(12);
        q.pos = 1;
        assert!(matches!(
            probe_incremental(src, &mut state, q, UPDATE),
            Err(StageError::Pending(Rule::Access(
                AccessRule::OptionalSuffix
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }
}
