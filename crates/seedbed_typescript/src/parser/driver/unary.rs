use super::yield_expression::same_line_operand;
use super::{Frame, Next, Reply, Step, cursor, failed, missing_expression, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, JsxEntry, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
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

fn operand(state: &mut Parser, inner: Request, item: Token) -> Step {
    let ctx = Context {
        jsx_entry: JsxEntry::Unary,
        ..inner.context
    };
    begin_prefix(state, inner, item, NodeRule::UnaryExpression, ctx)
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

pub(super) fn finish(state: &mut Parser, head: &Head, reply: Reply) -> Step {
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

pub(super) fn await_start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let kw = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwAwait {
        return failed(ParseError::Miss);
    }
    let next = match scan(src, kw.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !inner.context.await_context && !same_line_operand(&next) {
        return failed(ParseError::Miss);
    }
    operand(state, inner, kw)
}

pub(super) struct Assertion {
    saved: usize,
    start: usize,
    child: Request,
}

pub(super) fn assertion(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    if src.javascript.is_some() {
        return failed(ParseError::Miss);
    }
    if matches!(state.mode, Mode::Tsx) {
        return failed(ParseError::Miss);
    }
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::Less {
        return failed(ParseError::Miss);
    }
    let child = Request {
        pos: left.span.stop,
        ..inner
    };
    let head = Assertion {
        saved: state.log.checkpoint(),
        start: left.span.start,
        child,
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        child,
        Frame::AssertionType(head),
    )
}

fn exhausted(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Exhausted)
}

pub(super) fn asserted_type(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: &Assertion,
    reply: Reply,
) -> Step {
    let ty = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(ty) => ty,
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError {
                offset: head.child.pos,
            });
        }
        Err(StageError::Parse(ParseError::Exhausted)) => return exhausted(state, head.saved),
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let right = match scan(src, ty.stop, Goal::TypeDelimiter, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::Greater {
        return failed(ParseError::SyntaxError {
            offset: right.span.start,
        });
    }
    let child = Request {
        pos: right.span.stop,
        ..head.child
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    let next = Assertion {
        saved: head.saved,
        start: head.start,
        child,
    };
    Step::Call(
        Rule::Node(NodeRule::UnaryExpression),
        child,
        Frame::AssertionOperand(next, ty.node.id),
    )
}

pub(super) fn asserted_operand(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: &Assertion,
    ty: NodeId,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(value)) => publish(
            state,
            Node {
                span: Span {
                    start: head.start,
                    stop: value.span.stop,
                },
                context: head.child.context,
                kind: Kind::TypeAssertionExpression(ty, value.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, head.child.pos),
        Err(StageError::Parse(ParseError::Exhausted)) => exhausted(state, head.saved),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn fallback(inner: Request, jsx: bool) -> Step {
    let context = Context {
        jsx_entry: JsxEntry::Expression,
        ..inner.context
    };
    let child = Request { context, ..inner };
    if jsx {
        super::jsx_choice::root(child, false)
    } else {
        Step::Call(
            Rule::Node(NodeRule::UpdateExpression),
            child,
            Frame::Forward,
        )
    }
}

pub(super) fn unary_op(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Tilde
            | TokenKind::Bang
            | TokenKind::KwDelete
            | TokenKind::KwTypeof
            | TokenKind::KwVoid
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if unary_op(item.kind) {
        return operand(state, inner, item);
    }
    let jsx = matches!(state.mode, Mode::Tsx)
        && matches!(inner.context.jsx_entry, JsxEntry::Unary)
        && item.kind == TokenKind::Less;
    Step::Call(
        Rule::Node(NodeRule::AwaitExpression),
        inner,
        Frame::Retry(inner, Next::UnaryAssertion(jsx)),
    )
}

fn jsx_ahead(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(item) = scan(src, pos, Goal::Normal, mode) else {
        return false;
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

pub(super) fn update(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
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
        let context = Context {
            jsx_entry: JsxEntry::Expression,
            ..inner.context
        };
        return super::jsx_choice::root(Request { context, ..inner }, true);
    }
    Step::Call(
        Rule::Node(NodeRule::LeftHandSide),
        inner,
        Frame::UpdateOperand(inner.context),
    )
}

pub(super) fn postfix(
    src: Input<'_, '_>,
    state: &mut Parser,
    context: Context,
    reply: Reply,
) -> Step {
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
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, JsxEntry, Kind, Parsed, Parser, Request, StageError, Value};
    use crate::{Goal, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const UNARY: Rule = Rule::Node(NodeRule::UnaryExpression);
    const UPDATE: Rule = Rule::Node(NodeRule::UpdateExpression);
    const AWAIT: Rule = Rule::Node(NodeRule::AwaitExpression);
    const ASSERTION: Rule = Rule::Node(NodeRule::TypeAssertion);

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
    fn nested_operators_keep_their_own_context_and_token_order() {
        let src = b"delete typeof void +-!~x";
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(16);
        q.context.await_context = true;
        let item = parsed(src, &mut state, q, UNARY);
        assert_eq!((item.span.start, item.span.stop), (0, src.len()));
        let root = state.node(item.id).unwrap();
        assert!(matches!(root.context.jsx_entry, JsxEntry::Attribute));
        let Kind::DeleteExpression(id) = root.kind else {
            panic!("expected delete")
        };
        let Kind::TypeOfExpression(id) = state.node(id).unwrap().kind else {
            panic!("expected typeof")
        };
        let Kind::VoidExpression(id) = state.node(id).unwrap().kind else {
            panic!("expected void")
        };
        let mut child = state.node(id).unwrap();
        for expected in [
            TokenKind::Plus,
            TokenKind::Minus,
            TokenKind::Bang,
            TokenKind::Tilde,
        ] {
            let Kind::PrefixUnaryExpression { operator, operand } = child.kind else {
                panic!("expected a prefix")
            };
            assert!(operator == expected);
            assert!(matches!(child.context.jsx_entry, JsxEntry::Unary));
            assert!(child.context.await_context && child.context.decorator);
            assert!(!child.context.allow_in);
            assert_eq!(child.span.stop, src.len());
            child = state.node(operand).unwrap();
        }
        assert!(matches!(child.context.jsx_entry, JsxEntry::Expression));
        assert!(matches!(child.kind, Kind::Identifier));
        assert_eq!(state.log.checkpoint(), 8);
        assert!(matches!(state.log.token(6).unwrap().kind, TokenKind::Tilde));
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
    fn await_peeks_even_in_an_active_context() {
        for src in ["await x", "await #x", "await 1n", "await 'x'"] {
            let mut state = Parser::empty(Mode::Ts);
            let item = parsed(src.as_bytes(), &mut state, request(9), AWAIT);
            assert_eq!(item.span.stop, src.len());
            assert!(matches!(
                state.node(item.id).unwrap().kind,
                Kind::AwaitExpression(_)
            ));
        }
        for src in ["await\nx", "await +x", "await /x/g"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1), AWAIT),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
            let mut q = request(10);
            q.context.await_context = true;
            let item = parsed(src.as_bytes(), &mut state, q, AWAIT);
            assert_eq!(item.span.stop, src.len());
            assert!(matches!(
                state.node(item.id).unwrap().kind,
                Kind::AwaitExpression(_)
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(1);
        q.context.await_context = true;
        assert!(matches!(
            probe_incremental(b"await /*", &mut state, q, AWAIT),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 8 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn unary_fallback_spends_the_same_depth_at_each_alternative() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"x";
        let Step::Call(Rule::Node(NodeRule::AwaitExpression), q, frame) =
            enter(src, &mut state, request(1), UNARY)
        else {
            panic!("expected await")
        };
        assert_eq!(q.depth, 0);
        let Step::Call(Rule::Node(NodeRule::TypeAssertion), q, frame) = resume(
            src,
            &mut state,
            frame,
            Err(StageError::Parse(ParseError::Miss)),
        ) else {
            panic!("expected an assertion")
        };
        assert_eq!(q.depth, 0);
        let Step::Call(Rule::Node(NodeRule::UpdateExpression), q, _) = resume(
            src,
            &mut state,
            frame,
            Err(StageError::Parse(ParseError::Miss)),
        ) else {
            panic!("expected update")
        };
        assert_eq!((q.depth, q.pos), (0, 0));
        assert!(matches!(q.context.jsx_entry, JsxEntry::Expression));
        assert!(q.context.decorator && !q.context.allow_in);
    }

    #[test]
    fn jsx_and_assertion_lookahead_are_mode_sensitive() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1), ASSERTION),
            Err(StageError::Parse(ParseError::Miss))
        ));
        for src in ["<A/>", "<>=</>", "<class/>"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(2), UPDATE),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut parsed_state = Parser::empty(Mode::Tsx);
            let item = parsed(src.as_bytes(), &mut parsed_state, request(16), UPDATE);
            assert_eq!(item.span.stop, src.len());
            let root = parsed_state.node(item.id).unwrap();
            if src.starts_with("<>") {
                assert!(matches!(root.kind, Kind::JsxFragment(..)));
            } else {
                assert!(matches!(root.kind, Kind::JsxSelfClosingElement(..)));
            }
            assert!(matches!(root.context.jsx_entry, JsxEntry::Expression));
            let log = &parsed_state.log;
            assert!(matches!(log.token(0).unwrap().goal, Goal::Normal));
            assert!(matches!(
                log.token(log.checkpoint() - 1).unwrap().goal,
                Goal::JsxTag
            ));
        }
        for src in ["<+", "< /*", "<2"] {
            assert!(matches!(
                enter(src.as_bytes(), &mut state, request(2), UPDATE),
                Step::Call(Rule::Node(NodeRule::LeftHandSide), _, _)
            ));
        }
        let mut q = request(2);
        q.context.jsx_entry = JsxEntry::Unary;
        assert!(matches!(
            probe_incremental(b"<+", &mut state, q, UNARY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        q.depth = 16;
        assert!(matches!(
            probe_incremental(b"<+", &mut state, q, UNARY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 0 }))
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"<T>", &mut state, request(1), ASSERTION),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let missing = b"<{[K in T]: U; get x(){class C{}}}>";
        assert!(matches!(
            probe_incremental(missing, &mut Parser::empty(Mode::Ts), request(64), ASSERTION),
            Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == missing.len()
        ));
        assert!(matches!(
            suspend_declaration(
                b"<{[K in T]: U; get x(){class C{}}}>x",
                &mut state,
                request(64),
                ASSERTION,
            ),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert!(matches!(
            probe_incremental(b"<<T>", &mut state, request(1), ASSERTION),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    fn after_keyword(src: &[u8], state: &mut Parser, q: Request) -> Step {
        let mark = state.log.checkpoint();
        let Step::Call(Rule::Node(NodeRule::Type), child, frame) = enter(src, state, q, ASSERTION)
        else {
            panic!("expected an assertion type")
        };
        let left = state.log.token(mark).unwrap();
        assert!(matches!(left.goal, Goal::Normal));
        assert!(left.kind == TokenKind::Less);
        assert_eq!((child.pos, child.depth), (left.span.stop, q.depth - 1));
        assert!(child.context.decorator && !child.context.allow_in);
        assert!(matches!(child.context.jsx_entry, JsxEntry::Attribute));
        let ty = probe_incremental(src, state, child, Rule::Node(NodeRule::KeywordType));
        resume(src, state, frame, ty)
    }

    #[test]
    fn assertion_delimiter_follows_the_consumed_cursor() {
        let src = b"<[x]>y";
        let mut state = Parser::empty(Mode::Ts);
        let Step::Call(Rule::Node(NodeRule::Type), q, frame) =
            enter(src, &mut state, request(64), ASSERTION)
        else {
            panic!("expected a type")
        };
        let ty = probe_incremental(src, &mut state, q, Rule::Node(NodeRule::ElementAccess));
        assert!(matches!(ty, Ok(Value::At(p, 4)) if p.span.stop == 3));
        let Step::Call(Rule::Node(NodeRule::UnaryExpression), operand, _) =
            resume(src, &mut state, frame, ty)
        else {
            panic!("expected an operand")
        };
        assert_eq!(operand.pos, 5);
        assert_eq!(state.log.checkpoint(), 5);
        assert_eq!(state.log.token(4).unwrap().span.start, 4);
    }

    #[test]
    fn assertion_siblings_share_depth_and_keep_type_before_operand() {
        let src = b"  <number> !x";
        let mut state = Parser::empty(Mode::Ts);
        let Step::Call(Rule::Node(NodeRule::UnaryExpression), child, frame) =
            after_keyword(src, &mut state, request(16))
        else {
            panic!("expected an assertion operand")
        };
        assert_eq!((child.pos, child.depth), (10, 15));
        assert!(child.context.decorator && !child.context.allow_in);
        assert!(matches!(child.context.jsx_entry, JsxEntry::Attribute));
        let operand = probe_incremental(src, &mut state, child, UNARY);
        let Step::Done(Ok(Value::Node(p))) = resume(src, &mut state, frame, operand) else {
            panic!("expected a type assertion")
        };
        assert_eq!((p.span.start, p.span.stop), (2, src.len()));
        let root = state.node(p.id).unwrap();
        assert!(matches!(root.context.jsx_entry, JsxEntry::Attribute));
        let Kind::TypeAssertionExpression(ty, value) = root.kind else {
            panic!("expected a type assertion")
        };
        assert!(matches!(
            state.node(ty).unwrap().kind,
            Kind::KeywordType(TokenKind::KwNumber)
        ));
        assert!(matches!(
            state.node(value).unwrap().kind,
            Kind::PrefixUnaryExpression { .. }
        ));
        assert_eq!(state.log.checkpoint(), 5);
        let close = state.log.token(2).unwrap();
        assert!(matches!(close.goal, Goal::TypeDelimiter));
        assert!(close.kind == TokenKind::Greater);
    }

    #[test]
    fn assertions_cut_the_type_validate_the_close_and_recover_missing_operands() {
        for (text, at) in [("<   ;", 1), ("<number   ;", 10)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                after_keyword(text.as_bytes(), &mut state, request(4)),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset }))) if offset == at
            ));
        }
        for text in ["< /*", "<void /*"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                after_keyword(text.as_bytes(), &mut state, request(4)),
                Step::Done(Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                )))) if offset == text.len()
            ));
        }
        for (text, at) in [
            ("<number>   ;", 11),
            ("<number> // trailing", 8),
            ("<number>>=x", 8),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let src = text.as_bytes();
            let Step::Call(Rule::Node(NodeRule::UnaryExpression), child, frame) =
                after_keyword(src, &mut state, request(4))
            else {
                panic!("expected an assertion operand")
            };
            assert_eq!(child.pos, 8);
            let miss = Err(StageError::Parse(ParseError::Miss));
            assert!(matches!(
                resume(src, &mut state, frame, miss),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset }))) if offset == at
            ));
        }
    }

    #[test]
    fn pending_jsx_after_a_prefix_restores_the_prior_token() {
        let src = b"p!<A/>";
        let mut state = Parser::empty(Mode::Tsx);
        let name = Rule::Node(NodeRule::IdentifierReference);
        let first = parsed(src, &mut state, request(1), name);
        let mut q = request(16);
        q.pos = first.span.stop;
        let Step::Call(Rule::Node(NodeRule::UnaryExpression), child, frame) =
            enter(src, &mut state, q, UNARY)
        else {
            panic!("expected a unary operand")
        };
        assert_eq!(child.pos, 2);
        assert!(matches!(child.context.jsx_entry, JsxEntry::Unary));
        assert_eq!(state.log.checkpoint(), 2);
        let Step::Call(Rule::Node(NodeRule::AwaitExpression), next, retry) =
            enter(src, &mut state, child, UNARY)
        else {
            panic!("expected an await probe")
        };
        let reply = probe_incremental(src, &mut state, next, AWAIT);
        let Step::Call(Rule::Node(NodeRule::TypeAssertion), next, retry) =
            resume(src, &mut state, retry, reply)
        else {
            panic!("expected a type assertion probe")
        };
        let reply = probe_incremental(src, &mut state, next, ASSERTION);
        let Step::Call(Rule::Node(NodeRule::JsxFragment), next, choice) =
            resume(src, &mut state, retry, reply)
        else {
            panic!("expected a JSX fragment probe")
        };
        assert_eq!(next.pos, 2);
        assert!(matches!(next.context.jsx_entry, JsxEntry::Expression));
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::JsxFragment)));
        let Step::Done(reply) = resume(src, &mut state, choice, pending) else {
            panic!("pending must not retry a JSX element")
        };
        assert!(matches!(
            resume(src, &mut state, frame, reply),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::JsxFragment))))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, first.span.stop);
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn pending_assertion_operands_restore_the_prefix_before_the_type() {
        let src = b"p<number>x";
        let mut state = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        let _ = parsed(src, &mut state, request(1), name);
        let mut q = request(4);
        q.pos = 1;
        let Step::Call(Rule::Node(NodeRule::UnaryExpression), _, frame) =
            after_keyword(src, &mut state, q)
        else {
            panic!("expected an assertion operand")
        };
        assert_eq!(state.log.checkpoint(), 4);
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::JsxFragment)));
        assert!(matches!(
            resume(src, &mut state, frame, pending),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::JsxFragment))))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn cuts_blame_the_end_of_the_operator_before_trivia() {
        for (src, rule, expected) in [
            ("++   -x", UPDATE, 2),
            ("-- ;", UPDATE, 2),
            (" delete   ;", UNARY, 7),
            ("!  ;", UNARY, 1),
            ("await in x", AWAIT, 5),
        ] {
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
        let src = b"p typeof !<{[K in T]: U; get x(){class C{}}}>x";
        let name = Rule::Node(NodeRule::IdentifierReference);
        let _ = parsed(src, &mut state, request(1), name);
        let mut q = request(64);
        q.pos = 1;
        assert!(matches!(
            suspend_declaration(src, &mut state, q, UNARY),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            suspend_declaration(b"p ++x(z => {class C{}})", &mut state, q, UPDATE),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }
}
