use super::cursor::{self, Read};
use super::{BinaryFrame, Frame, Reply, Step, failed, missing_expression, pending};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Level {
    Multiplicative,
    Additive,
    Shift,
    Relational,
    Equality,
    BitwiseAnd,
    BitwiseXor,
    BitwiseOr,
    LogicalAnd,
    LogicalOr,
    Expression,
}

pub(super) struct Head {
    level: Level,
    saved: usize,
    depth: usize,
    context: Context,
}

pub(super) struct Prefix {
    head: Head,
    left: Parsed,
    operator: Parsed,
}

fn operand(level: Level) -> NodeRule {
    match level {
        Level::Multiplicative => NodeRule::ExponentiationExpression,
        Level::Additive => NodeRule::Multiplicative,
        Level::Shift => NodeRule::Additive,
        Level::Relational => NodeRule::Shift,
        Level::Equality => NodeRule::Relational,
        Level::BitwiseAnd => NodeRule::Equality,
        Level::BitwiseXor => NodeRule::BitwiseAnd,
        Level::BitwiseOr => NodeRule::BitwiseXor,
        Level::LogicalAnd => NodeRule::BitwiseOr,
        Level::LogicalOr => NodeRule::LogicalAnd,
        Level::Expression => NodeRule::AssignmentExpression,
    }
}

fn accepts(level: Level, kind: TokenKind, allow_in: bool) -> bool {
    match level {
        Level::Multiplicative => {
            kind == TokenKind::Star || kind == TokenKind::Slash || kind == TokenKind::Percent
        }
        Level::Additive => kind == TokenKind::Plus || kind == TokenKind::Minus,
        Level::Shift => {
            kind == TokenKind::LeftShift
                || kind == TokenKind::RightShift
                || kind == TokenKind::UnsignedRightShift
        }
        Level::Relational => {
            kind == TokenKind::Less
                || kind == TokenKind::Greater
                || kind == TokenKind::LessEqual
                || kind == TokenKind::GreaterEqual
                || kind == TokenKind::KwInstanceof
                || (allow_in && kind == TokenKind::KwIn)
        }
        Level::Equality => {
            kind == TokenKind::EqualEqual
                || kind == TokenKind::NotEqual
                || kind == TokenKind::StrictEqual
                || kind == TokenKind::StrictNotEqual
        }
        Level::BitwiseAnd => kind == TokenKind::Ampersand,
        Level::BitwiseXor => kind == TokenKind::Caret,
        Level::BitwiseOr => kind == TokenKind::Bar,
        Level::LogicalAnd => kind == TokenKind::LogicalAnd,
        Level::LogicalOr => kind == TokenKind::LogicalOr || kind == TokenKind::Nullish,
        Level::Expression => kind == TokenKind::Comma,
    }
}

fn scope(level: Level, ctx: Context) -> Context {
    if matches!(level, Level::Expression) {
        Context {
            allow_arrow_return: true,
            decorator: false,
            ..ctx
        }
    } else {
        ctx
    }
}

pub(super) fn start(state: &Parser, inner: Request, level: Level) -> Step {
    let context = scope(level, inner.context);
    let head = Head {
        level,
        saved: state.log.checkpoint(),
        depth: inner.depth,
        context,
    };
    Step::Call(
        Rule::Node(operand(level)),
        Request { context, ..inner },
        Frame::Binary(BinaryFrame::First(head)),
    )
}

fn escaped(level: Level, item: &Token) -> bool {
    matches!(level, Level::Relational)
        && (item.kind == TokenKind::KwIn || item.kind == TokenKind::KwInstanceof)
        && (item.flags.fixed || item.flags.braced)
}

pub(super) enum Assertion {
    As,
    Satisfies,
}

pub(super) struct Cast {
    head: Head,
    left: Parsed,
    kind: Assertion,
    pos: usize,
}

fn assertion(level: Level, item: &Token) -> Option<Assertion> {
    if !matches!(level, Level::Relational) || item.preceding_line_break() {
        return None;
    }
    if item.kind == TokenKind::KwAs {
        Some(Assertion::As)
    } else if item.kind == TokenKind::KwSatisfies {
        Some(Assertion::Satisfies)
    } else {
        None
    }
}

fn fallback(state: &mut Parser, head: Head, left: Read, item: Token) -> Step {
    let Some(kind) = assertion(head.level, &item) else {
        return cursor::done(left);
    };
    if item.flags.fixed || item.flags.braced {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let child = Request {
        pos: item.span.stop,
        depth: head.depth,
        context: head.context,
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        child,
        Frame::Binary(BinaryFrame::Assertion(Cast {
            head,
            left: left.node,
            kind,
            pos: child.pos,
        })),
    )
}

fn tail(src: Input<'_, '_>, state: &mut Parser, head: Head, left: Read) -> Step {
    let item = match scan(src, left.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let kind = item.kind;
    if !accepts(head.level, kind, head.context.allow_in) {
        return fallback(state, head, left, item);
    }
    if escaped(head.level, &item) {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let operator = match record(state, head.context, item, Kind::Operator(kind)) {
        Ok(op) => op,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: operator.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(operand(head.level)),
        child,
        Frame::Binary(BinaryFrame::Right(Prefix {
            head,
            left: left.node,
            operator,
        })),
    )
}

fn after_operand(kind: TokenKind) -> Option<NodeRule> {
    if kind == TokenKind::Power
        || kind == TokenKind::Star
        || kind == TokenKind::Slash
        || kind == TokenKind::Percent
    {
        Some(NodeRule::ExponentiationExpression)
    } else if kind == TokenKind::Plus || kind == TokenKind::Minus {
        Some(NodeRule::Multiplicative)
    } else if kind == TokenKind::LeftShift
        || kind == TokenKind::RightShift
        || kind == TokenKind::UnsignedRightShift
    {
        Some(NodeRule::Additive)
    } else {
        None
    }
}

fn after_type(src: Input<'_, '_>, state: &mut Parser, head: Head, left: Read) -> Step {
    let item = match scan(src, left.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let kind = item.kind;
    let Some(child) = after_operand(kind) else {
        return tail(src, state, head, left);
    };
    let operator = match record(state, head.context, item, Kind::Operator(kind)) {
        Ok(op) => op,
        Err(e) => return failed(e),
    };
    let q = Request {
        pos: operator.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(child),
        q,
        Frame::Binary(BinaryFrame::AfterType(Prefix {
            head,
            left: left.node,
            operator,
        })),
    )
}

pub(super) fn cast(src: Input<'_, '_>, state: &mut Parser, cast: Cast, reply: Reply) -> Step {
    let value = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(value) => value,
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError { offset: cast.pos });
        }
        Err(StageError::Pending(target)) => return pending(state, cast.head.saved, target),
        other => return Step::Done(other),
    };
    let kind = match cast.kind {
        Assertion::As => Kind::AsExpression(cast.left.id, value.node.id),
        Assertion::Satisfies => Kind::SatisfiesExpression(cast.left.id, value.node.id),
    };
    let node = Node {
        span: Span {
            start: cast.left.span.start,
            stop: value.node.span.stop,
        },
        context: cast.head.context,
        kind,
    };
    match state.push(node) {
        Ok(node) => after_type(
            src,
            state,
            cast.head,
            Read {
                node,
                stop: value.stop,
            },
        ),
        Err(e) => failed(e),
    }
}

pub(super) fn first(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(left) => tail(src, state, head, left),
            None => Step::Done(Ok(x)),
        },
        other => Step::Done(other),
    }
}

pub(super) fn right(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    reply: Reply,
    after: bool,
) -> Step {
    let value = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(value) => value,
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            if after {
                return missing_expression(src, state, prefix.operator.span.stop);
            }
            return failed(ParseError::SyntaxError {
                offset: prefix.operator.span.stop,
            });
        }
        Err(StageError::Pending(target)) => {
            state.log.rewind(prefix.head.saved);
            return Step::Done(Err(StageError::Pending(target)));
        }
        other => return Step::Done(other),
    };
    let node = Node {
        span: Span {
            start: prefix.left.span.start,
            stop: value.node.span.stop,
        },
        context: prefix.head.context,
        kind: Kind::BinaryExpression(prefix.left.id, prefix.operator.id, value.node.id),
    };
    match state.push(node) {
        Ok(node) => {
            let left = Read {
                node,
                stop: value.stop,
            };
            if after {
                after_type(src, state, prefix.head, left)
            } else {
                tail(src, state, prefix.head, left)
            }
        }
        Err(e) => failed(e),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const EXPRESSION: Rule = Rule::Node(NodeRule::Expression);
    const NAME: Rule = Rule::Node(NodeRule::IdentifierReference);
    const RELATIONAL: Rule = Rule::Node(NodeRule::Relational);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                decorator: true,
                allow_in: false,
                allow_arrow_return: false,
                yield_context: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn comma_folds_left_and_enters_the_expression_scope() {
        let src = b" yield ,yield, yield;";
        let mut state = Parser::empty(Mode::Tsx);
        for depth in 0..3 {
            assert!(matches!(
                probe_incremental(src, &mut state, request(depth), EXPRESSION),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(3), EXPRESSION)
        else {
            panic!("expected a comma expression")
        };
        let node = state.node(root.id).unwrap();
        assert_eq!((root.span.start, root.span.stop), (1, 20));
        let Kind::BinaryExpression(pair, second, z) = node.kind else {
            panic!("expected the outer comma")
        };
        let Kind::BinaryExpression(x, first, y) = state.node(pair).unwrap().kind else {
            panic!("expected a binary left child")
        };
        for (id, start, stop) in [(pair, 1, 13), (x, 1, 6), (y, 8, 13), (z, 15, 20)] {
            let item = state.node(id).unwrap();
            assert_eq!((item.span.start, item.span.stop), (start, stop));
        }
        for (id, start) in [(first, 7), (second, 13)] {
            let op = state.node(id).unwrap();
            assert!(matches!(op.kind, Kind::Operator(TokenKind::Comma)));
            assert_eq!((op.span.start, op.span.stop), (start, start + 1));
        }
        for id in [root.id, pair, x, first, y, second, z] {
            let ctx = state.node(id).unwrap().context;
            assert!(ctx.yield_context && !ctx.decorator && !ctx.allow_in);
            assert!(ctx.allow_arrow_return);
        }
        assert_eq!(state.log.checkpoint(), 5);
        assert!(state.log.token(5).is_none());
    }

    #[test]
    fn adjacent_operands_reuse_the_same_child_depth() {
        let mut src = b"yield".to_vec();
        for _ in 0..512 {
            src.extend_from_slice(b",yield");
        }
        let mut state = Parser::empty(Mode::Ts);
        let Ok(Value::Node(root)) = probe_incremental(&src, &mut state, request(3), EXPRESSION)
        else {
            panic!("expected all operands at depth three")
        };
        assert_eq!(root.span.stop, src.len());
        assert_eq!(state.log.checkpoint(), 1025);
        let mut id = root.id;
        for _ in 0..512 {
            let Kind::BinaryExpression(left, _, _) = state.node(id).unwrap().kind else {
                panic!("expected another comma")
            };
            id = left;
        }
        assert!(matches!(
            state.node(id).unwrap().kind,
            Kind::YieldExpression(None, None)
        ));
    }

    #[test]
    fn comma_operands_can_return_from_assignment_fallback() {
        let src = b"yield, x, yield* y";
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(32), EXPRESSION)
        else {
            panic!("expected a comma expression")
        };
        assert_eq!(root.span.stop, src.len());
        let Kind::BinaryExpression(pair, _, last) = state.node(root.id).unwrap().kind else {
            panic!("expected an outer comma")
        };
        let Kind::BinaryExpression(_, _, name) = state.node(pair).unwrap().kind else {
            panic!("expected an inner comma")
        };
        let Kind::YieldExpression(Some(_), Some(child)) = state.node(last).unwrap().kind else {
            panic!("expected a delegated yield")
        };
        for id in [name, child] {
            assert!(matches!(state.node(id).unwrap().kind, Kind::Identifier));
        }
        assert_eq!(state.log.checkpoint(), 7);
    }

    #[test]
    fn pending_operands_rewind_all_committed_commas() {
        for src in [
            "p (x)=>{class C{}}",
            "p yield,(x)=>{class C{}}",
            "p yield, yield, (x)=>{class C{}}",
            "p yield, yield* (x)=>{class C{}}",
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            assert!(probe_incremental(src, &mut state, request(1), NAME).is_ok());
            let mut q = request(32);
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut state, q, EXPRESSION),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert_eq!(state.log.token(0).unwrap().span.stop, 1);
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn comma_uses_the_committed_cursor_for_a_missing_operand() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"yield,  *";
        assert!(matches!(
            probe_incremental(src, &mut state, request(32), EXPRESSION),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
        ));
        let mut state = Parser::empty(Mode::Tsx);
        let Step::Call(rule, child, frame) = enter(src, &mut state, request(3), EXPRESSION) else {
            panic!("expected a left operand")
        };
        let reply = probe_incremental(src, &mut state, child, rule);
        let Step::Call(Rule::Node(NodeRule::AssignmentExpression), right, frame) =
            resume(src, &mut state, frame, reply)
        else {
            panic!("expected an assignment after the comma")
        };
        assert_eq!((right.pos, right.depth), (6, 2));
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut state, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 6
            })))
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"yield, /*", &mut state, request(3), EXPRESSION),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 9 }
            )))
        ));
    }

    #[test]
    fn binary_levels_reach_the_power_lookahead_before_unary() {
        for (owner, needed) in [
            (NodeRule::Multiplicative, 2),
            (NodeRule::Additive, 3),
            (NodeRule::Shift, 4),
            (NodeRule::Relational, 5),
            (NodeRule::Equality, 6),
            (NodeRule::BitwiseAnd, 7),
            (NodeRule::BitwiseXor, 8),
            (NodeRule::BitwiseOr, 9),
            (NodeRule::LogicalAnd, 10),
            (NodeRule::LogicalOr, 11),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let rule = Rule::Node(owner);
            assert!(matches!(
                probe_incremental(b"/*", &mut state, request(needed - 1), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(matches!(
                probe_incremental(b"/*", &mut state, request(needed), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 2 }
                )))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn comparisons_obey_allow_in_without_blocking_instanceof() {
        for (src, op) in [
            ("x in y", TokenKind::KwIn),
            ("x instanceof y", TokenKind::KwInstanceof),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let mut q = request(16);
            q.context.allow_in = op == TokenKind::KwIn;
            let result = probe_incremental(src.as_bytes(), &mut state, q, RELATIONAL);
            let Ok(Value::Node(root)) = result else {
                panic!("expected a comparison")
            };
            assert_eq!(root.span.stop, src.len());
            assert_eq!(state.log.checkpoint(), 3);
            assert!(state.log.token(1).unwrap().kind == op);
            if op == TokenKind::KwIn {
                let mut blocked = Parser::empty(Mode::Ts);
                assert!(matches!(
                    probe_incremental(src.as_bytes(), &mut blocked, request(16), RELATIONAL),
                    Ok(Value::Node(value)) if value.span.stop == 1
                ));
                assert_eq!(blocked.log.checkpoint(), 1);
            }
        }
    }

    #[test]
    fn escaped_keywords_fail_only_when_selected() {
        for src in [
            r"x \u0069n y",
            r"x \u{69}n y",
            r"x inst\u0061nceof y",
            r"x \u0061s T",
            r"x satisf\u{69}es T",
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(16);
            q.context.allow_in = true;
            q.context.type_probe = true;
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, q, RELATIONAL),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
            ));
        }
        for src in [
            r"x \u0069n y",
            "x\nas T",
            "x/*\r*/satisfies T",
            "x\u{2028}\\u0061s T",
        ] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(16), RELATIONAL),
                Ok(Value::Node(value)) if value.span.stop == 1
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    fn keyword_assertions(src: &[u8], s: &mut Parser, pos: usize) -> Step {
        let q = Request { pos, ..request(24) };
        let mut step = enter(src, s, q, RELATIONAL);
        while let Step::Call(Rule::Node(target), child, frame) = step {
            assert_eq!(child.depth, q.depth - 1);
            assert!(child.context.decorator && !child.context.allow_in);
            let rule = if matches!(target, NodeRule::Type) {
                NodeRule::KeywordType
            } else {
                target
            };
            let reply = probe_incremental(src, s, child, Rule::Node(rule));
            step = resume(src, s, frame, reply);
        }
        step
    }

    #[test]
    fn assertions_keep_their_tighter_suffixes_before_resuming_comparisons() {
        let src = b"x as number + y * z >> 2 > w satisfies boolean";
        let mut s = Parser::empty(Mode::Tsx);
        let Step::Done(Ok(Value::Node(n))) = keyword_assertions(src, &mut s, 0) else {
            panic!("expected both assertions")
        };
        assert_eq!((n.span.start, n.span.stop), (0, src.len()));
        let Kind::SatisfiesExpression(cmp, ty) = s.node(n.id).unwrap().kind else {
            panic!("expected satisfies")
        };
        assert!(matches!(
            s.node(ty).unwrap().kind,
            Kind::KeywordType(TokenKind::KwBoolean)
        ));
        let Kind::BinaryExpression(shift, gt, _) = s.node(cmp).unwrap().kind else {
            panic!("expected comparison")
        };
        assert!(matches!(
            s.node(gt).unwrap().kind,
            Kind::Operator(TokenKind::Greater)
        ));
        let Kind::BinaryExpression(sum, op, _) = s.node(shift).unwrap().kind else {
            panic!("expected shift")
        };
        assert!(matches!(
            s.node(op).unwrap().kind,
            Kind::Operator(TokenKind::RightShift)
        ));
        let Kind::BinaryExpression(cast, plus, product) = s.node(sum).unwrap().kind else {
            panic!("expected sum")
        };
        assert!(matches!(
            s.node(plus).unwrap().kind,
            Kind::Operator(TokenKind::Plus)
        ));
        assert!(matches!(s.node(cast).unwrap().kind, Kind::AsExpression(..)));
        assert!(matches!(
            s.node(product).unwrap().kind,
            Kind::BinaryExpression(..)
        ));
        assert_eq!(s.log.checkpoint(), 13);
        assert!(s.log.token(1).unwrap().kind == TokenKind::KwAs);
        assert!(s.log.token(11).unwrap().kind == TokenKind::KwSatisfies);
    }

    #[test]
    fn post_assertion_operators_distinguish_missing_types_and_missing_expressions() {
        for op in ["**", "*", "/", "%", "+", "-", "<<", ">>", ">>>"] {
            let text = alloc::format!("x satisfies number {op} y");
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                keyword_assertions(text.as_bytes(), &mut s, 0),
                Step::Done(Ok(Value::Node(n))) if n.span.stop == text.len()
            ));
            assert_eq!(s.log.checkpoint(), 5);
        }
        for (text, at) in [
            ("x as  ;", 4),
            ("x as number +   ;", 16),
            ("x satisfies number ** // e", 21),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                keyword_assertions(text.as_bytes(), &mut s, 0),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset }))) if at == offset
            ));
        }
    }

    #[test]
    fn ambiguous_left_angles_defer_to_type_argument_lookahead() {
        let src = b"x as number + y * z << 2 < w satisfies boolean";
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            keyword_assertions(src, &mut s, 0),
            Step::Done(Ok(Value::Node(n))) if n.span.stop == src.len()
        ));
        assert_eq!(s.log.checkpoint(), 13);
    }

    #[test]
    fn a_class_expression_after_a_type_extends_the_relational_suffix() {
        let src = b"p x as number + class C {}";
        let mut s = Parser::empty(Mode::Ts);
        assert!(probe_incremental(src, &mut s, request(1), NAME).is_ok());
        assert!(matches!(
            keyword_assertions(src, &mut s, 1),
            Step::Done(Ok(Value::Node(n))) if n.span.stop == src.len()
        ));
        assert_eq!(s.log.checkpoint(), 9);
    }

    #[test]
    fn assertions_request_the_type_without_spending_an_extra_depth() {
        let src = b"x satisfies /*";
        let mut state = Parser::empty(Mode::Tsx);
        let Step::Call(Rule::Node(NodeRule::Shift), _, frame) =
            enter(src, &mut state, request(1), RELATIONAL)
        else {
            panic!("expected a shift operand")
        };
        let left = probe_incremental(src, &mut state, request(1), NAME);
        let Step::Call(Rule::Node(NodeRule::Type), child, frame) =
            resume(src, &mut state, frame, left)
        else {
            panic!("expected a type")
        };
        assert_eq!((child.pos, child.depth), (11, 0));
        assert!(child.context.decorator && !child.context.allow_in);
        let reply = probe_incremental(src, &mut state, child, Rule::Node(NodeRule::Type));
        assert!(matches!(
            resume(src, &mut state, frame, reply),
            Step::Done(Err(StageError::Parse(ParseError::Exhausted)))
        ));
    }

    #[test]
    fn pending_assertions_restore_the_prefix_across_binary_levels() {
        for src in [
            "p x as {[K in T]: U; get x(){class C{}}}",
            "p x>=y satisfies {[K in T]: U; get x(){class C{}}}",
            "p a==b && x>y as {[K in T]: U; get x(){class C{}}}",
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            assert!(probe_incremental(src, &mut state, request(1), NAME).is_ok());
            let mut q = request(64);
            q.pos = 1;
            let rule = Rule::Node(NodeRule::LogicalOr);
            assert!(matches!(
                suspend_declaration(src, &mut state, q, rule),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
            assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        }
    }

    #[test]
    fn only_a_consumed_comparison_cuts_the_missing_shift_operand() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b";", &mut state, request(16), RELATIONAL),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"x >=  ;", &mut state, request(16), RELATIONAL),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
    }

    fn with_names(src: &[u8], state: &mut Parser, owner: NodeRule) -> Step {
        let mut step = enter(src, state, request(2), Rule::Node(owner));
        while let Step::Call(_, child, frame) = step {
            assert_eq!(child.depth, 1);
            assert!(child.context.decorator);
            let reply = probe_incremental(src, state, child, NAME);
            step = resume(src, state, frame, reply);
        }
        step
    }

    fn assert_operators(owner: NodeRule, src: &[u8]) {
        let mut state = Parser::empty(Mode::Tsx);
        let Step::Done(Ok(Value::Node(root))) = with_names(src, &mut state, owner) else {
            panic!("expected a binary expression")
        };
        let stop = src.len() - 2;
        assert_eq!((root.span.start, root.span.stop), (0, stop));
        let mut item = state.node(root.id).unwrap();
        let mut tokens = 1;
        while let Kind::BinaryExpression(left, op, right) = item.kind {
            let op = state.node(op).unwrap();
            let right = state.node(right).unwrap();
            assert!(matches!(op.kind, Kind::Operator(_)));
            assert!(op.context.decorator && item.context.decorator);
            assert_eq!(right.span.start, op.span.stop);
            assert_eq!(right.span.stop, item.span.stop);
            item = state.node(left).unwrap();
            assert_eq!(item.span.stop, op.span.start);
            tokens += 2;
        }
        assert!(matches!(item.kind, Kind::Identifier));
        assert_eq!(item.span.stop, 1);
        assert_eq!(state.log.checkpoint(), tokens);
    }

    #[test]
    fn each_level_selects_its_operators_and_leaves_the_next_token() {
        for (owner, src) in [
            (NodeRule::Multiplicative, "a*b/c%d+e"),
            (NodeRule::Additive, "a+b-c~d"),
            (NodeRule::Shift, "a<<b>>c>>>d<e"),
            (NodeRule::Relational, "a<b>c<=d>=e?f"),
            (NodeRule::Equality, "a==b!=c===d!==e&f"),
            (NodeRule::BitwiseAnd, "a&b^c"),
            (NodeRule::BitwiseXor, "a^b|c"),
            (NodeRule::BitwiseOr, "a|b&c"),
            (NodeRule::LogicalAnd, "a&&b|c"),
            (NodeRule::LogicalOr, "a||b??c?d"),
        ] {
            assert_operators(owner, src.as_bytes());
        }
    }

    #[test]
    fn misses_after_the_operator_are_cut_before_trivia() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            with_names(b" +x", &mut state, NodeRule::Additive),
            Step::Done(Err(StageError::Parse(ParseError::Miss)))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            with_names(b"x +  *", &mut state, NodeRule::Additive),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 3
            })))
        ));
        for src in ["x /*", "x + /*", "x + y /*"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                with_names(src.as_bytes(), &mut state, NodeRule::Additive),
                Step::Done(Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                )))) if offset == src.len()
            ));
        }
    }
}
