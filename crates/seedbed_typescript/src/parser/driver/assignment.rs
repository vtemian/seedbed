use super::{Frame, Reply, Step, cursor, pending, power};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, NodeId, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};

pub(super) struct Head {
    saved: usize,
    inner: Request,
    left: cursor::Read,
}

pub(super) fn left_hand_side(state: &Parser, id: NodeId) -> bool {
    let Some(node) = state.node(id) else {
        return false;
    };
    matches!(
        node.kind,
        Kind::Identifier
            | Kind::PrivateIdentifier
            | Kind::NumericLiteral
            | Kind::BigIntLiteral
            | Kind::RegularExpressionLiteral
            | Kind::StringLiteral { .. }
            | Kind::NullKeyword
            | Kind::TrueKeyword
            | Kind::FalseKeyword
            | Kind::ThisKeyword
            | Kind::SuperKeyword
            | Kind::ImportKeyword
            | Kind::MetaProperty { .. }
            | Kind::ParenthesizedExpression(_)
            | Kind::ArrayLiteralExpression(..)
            | Kind::ObjectLiteralExpression(..)
            | Kind::PropertyAccessExpression { .. }
            | Kind::ElementAccessExpression(..)
            | Kind::CallExpression(..)
            | Kind::FunctionExpression(..)
            | Kind::ClassExpression(..)
            | Kind::ExpressionWithTypeArguments(..)
            | Kind::HeritageBase(_)
            | Kind::NewExpression(..)
            | Kind::NonNullExpression(_)
            | Kind::Optional(..)
            | Kind::NoSubstitutionTemplateLiteral
            | Kind::TemplateExpression(..)
            | Kind::JsxElement(..)
            | Kind::JsxSelfClosingElement(..)
            | Kind::JsxFragment(..)
            | Kind::TaggedTemplateExpression(..)
    )
}

pub(super) fn fallback(state: &Parser, inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ConditionalExpression),
        inner,
        Frame::AssignmentHead(state.log.checkpoint(), inner),
    )
}

pub(super) fn after_head(state: &Parser, saved: usize, inner: Request, reply: Reply) -> Step {
    let left = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(left) => left,
            None => return Step::Done(Ok(x)),
        },
        other => return Step::Done(other),
    };
    if left_hand_side(state, left.node.id) {
        let child = Request {
            pos: left.stop,
            ..inner
        };
        Step::Call(
            Rule::Node(NodeRule::AssignmentOperator),
            child,
            Frame::AssignmentOperator(Head { saved, inner, left }),
        )
    } else {
        cursor::done(left)
    }
}

pub(super) fn after_operator(state: &mut Parser, head: &Head, reply: Reply) -> Step {
    let operator = match reply {
        Ok(Value::Node(operator)) => operator,
        Err(StageError::Parse(ParseError::Miss)) => return cursor::done(head.left),
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let child = Request {
        pos: operator.span.stop,
        ..head.inner
    };
    let prefix = power::Prefix {
        saved: head.saved,
        context: head.inner.context,
        left: head.left.node,
        operator,
    };
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        child,
        Frame::PowerRight(prefix),
    )
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, NodeId, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const ASSIGNMENT: Rule = Rule::Node(NodeRule::AssignmentExpression);

    fn request(pos: usize) -> Request {
        Request {
            pos,
            depth: 64,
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
            panic!("expected an assignment")
        };
        let op = state.node(op).unwrap();
        assert!(matches!(op.kind, Kind::Operator(k) if k == expected));
        assert!(op.context.decorator && !node.context.allow_in);
        assert_eq!(node.span.start, state.node(left).unwrap().span.start);
        assert_eq!(node.span.stop, state.node(right).unwrap().span.stop);
        (left, right)
    }

    #[test]
    fn the_right_operand_prefers_an_arrow_with_an_assignment_body() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"x = y => z += w";
        let mut q = request(0);
        q.context.allow_arrow_return = false;
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, q, ASSIGNMENT) else {
            panic!("expected an assignment")
        };
        assert_eq!(root.span.stop, src.len());
        let (_, right) = binary(&state, root.id, TokenKind::Equal);
        let Kind::SimpleArrow { body, .. } = state.node(right).unwrap().kind else {
            panic!("expected an arrow on the right")
        };
        let (left, last) = binary(&state, body, TokenKind::PlusAssign);
        for id in [root.id, right, body, left, last] {
            assert!(!state.node(id).unwrap().context.allow_arrow_return);
        }
        assert_eq!(state.node(left).unwrap().span.start, 9);
        assert_eq!(state.node(last).unwrap().span.stop, src.len());
        assert_eq!(state.log.checkpoint(), 7);
        assert!(matches!(state.log.token(3).unwrap().kind, TokenKind::Arrow));
    }

    #[test]
    fn assignment_uses_all_sixteen_operators_as_single_tokens() {
        for (src, kind) in [
            ("a=b", TokenKind::Equal),
            ("a+=b", TokenKind::PlusAssign),
            ("a-=b", TokenKind::MinusAssign),
            ("a*=b", TokenKind::StarAssign),
            ("a**=b", TokenKind::PowerAssign),
            ("a/=b", TokenKind::SlashAssign),
            ("a%=b", TokenKind::PercentAssign),
            ("a<<=b", TokenKind::LeftShiftAssign),
            ("a>>=b", TokenKind::RightShiftAssign),
            ("a>>>=b", TokenKind::UnsignedRightShiftAssign),
            ("a&=b", TokenKind::AmpersandAssign),
            ("a|=b", TokenKind::BarAssign),
            ("a^=b", TokenKind::CaretAssign),
            ("a&&=b", TokenKind::LogicalAndAssign),
            ("a||=b", TokenKind::LogicalOrAssign),
            ("a??=b", TokenKind::NullishAssign),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(root)) =
                probe_incremental(src.as_bytes(), &mut state, request(0), ASSIGNMENT)
            else {
                panic!("expected {src} to assign")
            };
            assert_eq!(root.span.stop, src.len());
            let (left, right) = binary(&state, root.id, kind);
            assert!(matches!(state.node(left).unwrap().kind, Kind::Identifier));
            assert!(matches!(state.node(right).unwrap().kind, Kind::Identifier));
            assert_eq!(state.log.checkpoint(), 3);
            assert!(state.log.token(1).unwrap().kind == kind);
        }
    }

    #[test]
    fn assignments_associate_right_and_preserve_no_in() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" a.b = c += d in e";
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(0), ASSIGNMENT)
        else {
            panic!("expected nested assignments")
        };
        assert_eq!((root.span.start, root.span.stop), (1, 13));
        let (left, rest) = binary(&state, root.id, TokenKind::Equal);
        let (_, right) = binary(&state, rest, TokenKind::PlusAssign);
        assert!(matches!(
            state.node(left).unwrap().kind,
            Kind::PropertyAccessExpression { .. }
        ));
        assert!(!state.node(right).unwrap().context.allow_in);
        assert_eq!(state.log.checkpoint(), 7);
    }

    #[test]
    fn functions_and_classes_take_compound_assignments_before_target_checks() {
        for (src, kind) in [
            ("class C{} += x", TokenKind::PlusAssign),
            ("function(){} += x", TokenKind::PlusAssign),
            ("async function* f(){} ||= x", TokenKind::LogicalOrAssign),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(Value::Node(root)) =
                probe_incremental(src.as_bytes(), &mut state, request(0), ASSIGNMENT)
            else {
                panic!("expected an assignment")
            };
            assert_eq!(root.span.stop, src.len());
            let (left, right) = binary(&state, root.id, kind);
            let lhs = &state.node(left).unwrap().kind;
            if src.starts_with("class") {
                assert!(matches!(lhs, Kind::ClassExpression(..)));
            } else {
                assert!(matches!(lhs, Kind::FunctionExpression(..)));
            }
            assert!(matches!(state.node(right).unwrap().kind, Kind::Identifier));
        }
    }

    #[test]
    fn a_plain_equal_after_the_closing_brace_is_a_block_error() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"function(){} = x", &mut state, request(0), ASSIGNMENT),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 13 }))
        ));
    }

    #[test]
    fn only_a_left_hand_side_takes_the_assignment_suffix() {
        for (src, stop, count) in [("a + b = c", 5, 3), ("x++ ||= y", 3, 2), ("!x=y", 2, 2)] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(Value::Node(root)) =
                probe_incremental(src.as_bytes(), &mut state, request(0), ASSIGNMENT)
            else {
                panic!("expected a conditional head")
            };
            assert_eq!(root.span.stop, stop);
            assert_eq!(state.log.checkpoint(), count);
        }
    }

    #[test]
    fn the_operator_commits_to_an_operand_and_preserves_lexical_errors() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"a =   ;", &mut state, request(0), ASSIGNMENT),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 3 }))
        ));
        assert!(matches!(
            probe_incremental(b"a=/*", &mut state, request(0), ASSIGNMENT),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 4 }
            )))
        ));
    }

    #[test]
    fn pending_inside_the_right_operand_rewinds_the_chain() {
        let src = b"p a=b+=!<{[K in T]: U; get x(){class C{}}}>c";
        let mut state = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, request(0), name).is_ok());
        assert!(matches!(
            suspend_declaration(src, &mut state, request(1), ASSIGNMENT),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }
}
