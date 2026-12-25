use super::{Frame, Reply, Step, cursor, failed, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

#[derive(Clone, Copy)]
enum Operand {
    Direct(usize),
    Delegate(Span),
}

impl Operand {
    fn pos(self) -> usize {
        match self {
            Self::Direct(pos) => pos,
            Self::Delegate(span) => span.stop,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    start: usize,
    context: Context,
    operand: Operand,
}

pub(super) fn same_line_operand(item: &Token) -> bool {
    !item.preceding_line_break()
        && (NameRole::Property.accepts(item.kind)
            || matches!(
                item.kind,
                TokenKind::PrivateIdentifier
                    | TokenKind::NumericLiteral
                    | TokenKind::BigIntLiteral
                    | TokenKind::StringLiteral
            ))
}

pub(super) fn binary_lead(allow_in: bool, kind: TokenKind) -> bool {
    if kind == TokenKind::KwIn {
        return allow_in;
    }
    matches!(
        kind,
        TokenKind::KwAs
            | TokenKind::KwSatisfies
            | TokenKind::Power
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::LeftShift
            | TokenKind::RightShift
            | TokenKind::UnsignedRightShift
            | TokenKind::Less
            | TokenKind::Greater
            | TokenKind::LessEqual
            | TokenKind::GreaterEqual
            | TokenKind::KwInstanceof
            | TokenKind::EqualEqual
            | TokenKind::NotEqual
            | TokenKind::StrictEqual
            | TokenKind::StrictNotEqual
            | TokenKind::Ampersand
            | TokenKind::Caret
            | TokenKind::Bar
            | TokenKind::LogicalAnd
            | TokenKind::LogicalOr
            | TokenKind::Nullish
    )
}

fn expression_atom(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwThis
            | TokenKind::KwSuper
            | TokenKind::KwNull
            | TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::NumericLiteral
            | TokenKind::BigIntLiteral
            | TokenKind::StringLiteral
            | TokenKind::TemplateHead
            | TokenKind::NoSubstitutionTemplateLiteral
            | TokenKind::Backtick
            | TokenKind::LeftParen
            | TokenKind::LeftBracket
            | TokenKind::LeftBrace
            | TokenKind::KwFunction
            | TokenKind::KwClass
            | TokenKind::KwNew
            | TokenKind::SlashAssign
            | TokenKind::Tilde
            | TokenKind::Bang
            | TokenKind::KwDelete
            | TokenKind::KwTypeof
            | TokenKind::KwVoid
            | TokenKind::Increment
            | TokenKind::Decrement
            | TokenKind::PrivateIdentifier
            | TokenKind::At
            | TokenKind::RightShiftAssign
            | TokenKind::UnsignedRightShiftAssign
    )
}

fn expression_lead(allow_in: bool, kind: TokenKind) -> bool {
    if expression_atom(kind) {
        return true;
    }
    NameRole::Ordinary.accepts(kind) || binary_lead(allow_in, kind)
}

pub(super) fn expression_start(
    src: Input<'_, '_>,
    mode: Mode,
    allow_in: bool,
    next: &Token,
) -> bool {
    if next.kind != TokenKind::KwImport {
        return expression_lead(allow_in, next.kind);
    }
    let Ok(after) = scan(src, next.span.stop, Goal::Normal, mode) else {
        return false;
    };
    matches!(
        after.kind,
        TokenKind::LeftParen | TokenKind::Less | TokenKind::Dot
    )
}

fn delegated(kind: TokenKind) -> bool {
    kind == TokenKind::Star
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let keyword = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if keyword.kind != TokenKind::KwYield {
        return failed(ParseError::Miss);
    }
    let next = match scan(src, keyword.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let context = inner.context;
    if !context.yield_context && !same_line_operand(&next) {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let span = keyword.span;
    if let Err(e) = state.log.push(keyword) {
        return failed(e);
    }
    if next.preceding_line_break() || !expression_start(src, state.mode, context.allow_in, &next) {
        return publish(
            state,
            Node {
                span,
                context,
                kind: Kind::YieldExpression(None, None),
            },
        );
    }
    let operand = if delegated(next.kind) {
        let star = next.span;
        if let Err(e) = state.log.push(next) {
            return failed(e);
        }
        Operand::Delegate(star)
    } else {
        Operand::Direct(span.stop)
    };
    let head = Head {
        saved,
        start: span.start,
        context,
        operand,
    };
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        inner.fresh_assignment(operand.pos()),
        Frame::YieldOperand(head),
    )
}

fn wrap(state: &mut Parser, head: Head, value: Parsed) -> Step {
    let star = match head.operand {
        Operand::Direct(_) => None,
        Operand::Delegate(span) => {
            let item = Node {
                span,
                context: head.context,
                kind: Kind::Operator(TokenKind::Star),
            };
            match state.push(item) {
                Ok(operator) => Some(operator.id),
                Err(e) => return failed(e),
            }
        }
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: value.span.stop,
            },
            context: head.context,
            kind: Kind::YieldExpression(star, Some(value.id)),
        },
    )
}

pub(super) fn finish(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => cursor::carry(wrap(state, head, item.node), item.stop),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Pending(rule)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(rule)))
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.operand.pos(),
        }),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    fn generator(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_arrow_return: false,
                ..Context::root()
            },
        }
    }

    fn assignment(src: &[u8], state: &mut Parser, depth: usize) -> super::Reply {
        probe_incremental(
            src,
            state,
            generator(depth),
            Rule::Node(NodeRule::AssignmentExpression),
        )
    }

    #[test]
    fn delegated_yield_uses_two_assignment_and_two_yield_entries() {
        let src = b" yield* yield;";
        let mut state = Parser::empty(Mode::Ts);
        let Ok(Value::Node(item)) = assignment(src, &mut state, 4) else {
            panic!("expected delegated yield")
        };
        assert_eq!((item.span.start, item.span.stop), (1, 13));
        assert_eq!(state.log.checkpoint(), 3);
        let Kind::YieldExpression(Some(op), Some(child)) = state.node(item.id).unwrap().kind else {
            panic!("expected a star and operand")
        };
        assert!(!state.node(item.id).unwrap().context.allow_arrow_return);
        assert!(!state.node(op).unwrap().context.allow_arrow_return);
        assert!(state.node(child).unwrap().context.allow_arrow_return);
        assert!(matches!(
            state.node(op).unwrap().kind,
            Kind::Operator(TokenKind::Star)
        ));
        assert!(matches!(
            state.node(child).unwrap().kind,
            Kind::YieldExpression(None, None)
        ));
        assert!(matches!(
            assignment(src, &mut state, 3),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }

    #[test]
    fn a_pending_arrow_body_restores_the_prefix_through_nested_operands() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(assignment(b"yield\nx", &mut state, 2).is_ok());
        assert!(matches!(
            suspend_declaration(
                b"yield* yield x=>{class C{}}",
                &mut state,
                generator(16),
                Rule::Node(NodeRule::AssignmentExpression),
            ),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn growing_the_continuation_stack_preserves_the_exact_depth_boundary() {
        let count = 512;
        let src = b"yield ".repeat(count);
        let mut state = Parser::empty(Mode::Ts);
        assert!(assignment(&src, &mut state, 2 * count).is_ok());
        assert_eq!(state.log.checkpoint(), count);
        assert!(matches!(
            assignment(&src, &mut state, 2 * count - 1),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
