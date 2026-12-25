use super::unary::unary_op;
use super::{Frame, Reply, Step, cursor, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

pub(super) struct Base {
    saved: usize,
    inner: Request,
    start: usize,
    kind: TokenKind,
}

pub(super) struct Prefix {
    pub(super) saved: usize,
    pub(super) context: Context,
    pub(super) left: Parsed,
    pub(super) operator: Parsed,
}

pub(super) fn allows(mode: Mode, kind: TokenKind) -> bool {
    if kind == TokenKind::Less {
        return matches!(mode, Mode::Tsx);
    }
    !unary_op(kind) && kind != TokenKind::KwAwait
}

pub(super) fn start(src: Input<'_, '_>, state: &Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let base = Base {
        saved: state.log.checkpoint(),
        inner,
        start: item.span.start,
        kind: item.kind,
    };
    Step::Call(
        Rule::Node(NodeRule::UnaryExpression),
        inner,
        Frame::PowerBase(base),
    )
}

pub(super) fn after_base(
    src: Input<'_, '_>,
    state: &mut Parser,
    base: &Base,
    reply: Reply,
) -> Step {
    let left = match reply {
        Ok(Value::Node(left)) => left,
        other => return Step::Done(other),
    };
    let item = match scan(src, left.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Power {
        return Step::Done(Ok(Value::Node(left)));
    }
    if !allows(state.mode, base.kind) {
        return failed(ParseError::SyntaxError { offset: base.start });
    }
    let context = base.inner.context;
    let kind = item.kind;
    let operator = match record(state, context, item, Kind::Operator(kind)) {
        Ok(op) => op,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: operator.span.stop,
        ..base.inner
    };
    let head = Prefix {
        saved: base.saved,
        context,
        left,
        operator,
    };
    Step::Call(
        Rule::Node(NodeRule::ExponentiationExpression),
        child,
        Frame::PowerRight(head),
    )
}

pub(super) fn right(state: &mut Parser, head: &Prefix, reply: Reply) -> Step {
    match reply {
        Ok(x) => {
            let Some(item) = cursor::unpack(&x) else {
                return Step::Done(Ok(x));
            };
            let value = item.node;
            cursor::publish(
                state,
                Node {
                    span: Span {
                        start: head.left.span.start,
                        stop: value.span.stop,
                    },
                    context: head.context,
                    kind: Kind::BinaryExpression(head.left.id, head.operator.id, value.id),
                },
                item.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.operator.span.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, NodeId, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    const POWER: Rule = Rule::Node(NodeRule::ExponentiationExpression);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                decorator: true,
                allow_in: false,
                ..Context::root()
            },
        }
    }

    fn binary(state: &Parser, id: NodeId, expected: TokenKind) -> (NodeId, NodeId) {
        let node = state.node(id).unwrap();
        let Kind::BinaryExpression(left, op, right) = node.kind else {
            panic!("expected a binary expression")
        };
        let op = state.node(op).unwrap();
        assert!(matches!(op.kind, Kind::Operator(k) if k == expected));
        assert!(op.context.decorator && !node.context.allow_in);
        assert_eq!(node.span.start, state.node(left).unwrap().span.start);
        assert_eq!(node.span.stop, state.node(right).unwrap().span.stop);
        (left, right)
    }

    #[test]
    fn powers_associate_right_and_accept_a_unary_right_operand() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" ++x ** y++ ** -z";
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(16), POWER) else {
            panic!("expected a power")
        };
        assert_eq!((root.span.start, root.span.stop), (1, src.len()));
        let (x, rest) = binary(&state, root.id, TokenKind::Power);
        let (y, z) = binary(&state, rest, TokenKind::Power);
        assert!(matches!(
            state.node(x).unwrap().kind,
            Kind::PrefixUnaryExpression {
                operator: TokenKind::Increment,
                ..
            }
        ));
        assert!(matches!(
            state.node(y).unwrap().kind,
            Kind::PostfixUnaryExpression {
                operator: TokenKind::Increment,
                ..
            }
        ));
        assert!(matches!(
            state.node(z).unwrap().kind,
            Kind::PrefixUnaryExpression {
                operator: TokenKind::Minus,
                ..
            }
        ));
        assert_eq!(state.log.checkpoint(), 8);
        assert!(matches!(state.log.token(2).unwrap().kind, TokenKind::Power));
        assert!(matches!(state.log.token(5).unwrap().kind, TokenKind::Power));
    }

    #[test]
    fn arithmetic_levels_compose_with_power_and_leave_assignment() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"a>>b+c*d**e**=x";
        let rule = Rule::Node(NodeRule::Shift);
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(16), rule) else {
            panic!("expected a shift")
        };
        let (_, add) = binary(&state, root.id, TokenKind::RightShift);
        let (_, mul) = binary(&state, add, TokenKind::Plus);
        let (_, exp) = binary(&state, mul, TokenKind::Star);
        let (_, last) = binary(&state, exp, TokenKind::Power);
        assert!(matches!(state.node(last).unwrap().kind, Kind::Identifier));
        assert_eq!(root.span.stop, src.len() - 4);
        assert_eq!(state.log.checkpoint(), 9);
    }

    #[test]
    fn invalid_bases_and_missing_operands_have_distinct_offsets() {
        for (src, expected) in [
            ("-x ** y", 0),
            (" /* */ typeof x ** y", 7),
            ("await++ ** y", 0),
            ("x ** -y ** z", 5),
            ("x **  ;", 4),
            ("x ** !", 6),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(16), POWER),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
            ));
        }
    }

    #[test]
    fn a_pending_right_operand_rewinds_the_whole_power() {
        let src = b"p x ** y ** !<{[K in T]: U; get x(){class C{}}}>z";
        let mut state = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
        let mut q = request(64);
        q.pos = 1;
        assert!(matches!(
            suspend_declaration(src, &mut state, q, POWER),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }
}
