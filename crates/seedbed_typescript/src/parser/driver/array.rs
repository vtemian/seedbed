use super::list::{self, Head};
use super::{Frame, Reply, Step, cursor, elision, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{ItemsRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum SpreadForm {
    Element,
    Property,
}

fn spread_fallback(form: SpreadForm, inner: Request) -> Step {
    match form {
        SpreadForm::Element => failed(ParseError::Miss),
        SpreadForm::Property => super::object_entry::fallback(inner),
    }
}

fn spread_kind(form: SpreadForm, child: NodeId) -> Kind {
    match form {
        SpreadForm::Element => Kind::SpreadElement(child),
        SpreadForm::Property => Kind::SpreadAssignment(child),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Spread {
    form: SpreadForm,
    saved: usize,
    dots: Span,
    context: Context,
}

pub(super) fn spread(
    src: Input<'_, '_>,
    state: &mut Parser,
    inner: Request,
    form: SpreadForm,
) -> Step {
    let token = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if token.kind != TokenKind::Ellipsis {
        return spread_fallback(form, inner);
    }
    let head = Spread {
        form,
        saved: state.log.checkpoint(),
        dots: token.span,
        context: inner.context,
    };
    if let Err(e) = state.log.push(token) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        inner.fresh_assignment(head.dots.stop),
        Frame::SpreadOperand(head),
    )
}

pub(super) fn after_spread(state: &mut Parser, head: Spread, reply: Reply) -> Step {
    match reply {
        Ok(value) => {
            let Some(child) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            cursor::publish(
                state,
                Node {
                    span: Span {
                        start: head.dots.start,
                        stop: child.node.span.stop,
                    },
                    context: head.context,
                    kind: spread_kind(head.form, child.node.id),
                },
                child.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.dots.stop,
        }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

fn choice(inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::SpreadElement),
        inner,
        Frame::AfterSpread(inner.fresh_assignment(inner.pos)),
    )
}

pub(super) fn argument(inner: Request) -> Step {
    choice(Request {
        context: Context {
            allow_in: true,
            allow_arrow_return: true,
            decorator: false,
            ..inner.context
        },
        ..inner
    })
}

pub(super) fn element(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Comma {
        return choice(inner);
    }
    elision(state, inner, item)
}

pub(super) fn next(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(NodeRule::ArrayElement),
        child,
        Frame::ArrayElements(head),
    )
}

pub(super) fn elements(state: &Parser, inner: Request) -> Step {
    let start = Span {
        start: inner.pos,
        stop: inner.pos,
    };
    next(list::begin(state.log.checkpoint(), inner, start))
}

#[derive(Clone, Copy)]
pub(super) enum Form {
    Array,
    Object,
}

fn opening(form: Form) -> TokenKind {
    match form {
        Form::Array => TokenKind::LeftBracket,
        Form::Object => TokenKind::LeftBrace,
    }
}

fn closing(form: Form) -> TokenKind {
    match form {
        Form::Array => TokenKind::RightBracket,
        Form::Object => TokenKind::RightBrace,
    }
}

fn items_rule(form: Form) -> ItemsRule {
    match form {
        Form::Array => ItemsRule::ArrayElements,
        Form::Object => ItemsRule::PropertyList,
    }
}

fn literal_kind(form: Form, items: Items, multi_line: bool) -> Kind {
    match form {
        Form::Array => Kind::ArrayLiteralExpression(items, multi_line),
        Form::Object => Kind::ObjectLiteralExpression(items, multi_line),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Literal {
    form: Form,
    saved: usize,
    left: Span,
    context: Context,
    multi_line: bool,
}

pub(super) fn literal(src: Input<'_, '_>, state: &mut Parser, inner: Request, form: Form) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != opening(form) {
        return failed(ParseError::Miss);
    }
    let first = match scan(src, left.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let head = Literal {
        form,
        saved: state.log.checkpoint(),
        left: left.span,
        context: inner.context,
        multi_line: first.preceding_line_break(),
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Items(items_rule(form)),
        Request {
            pos: head.left.stop,
            ..inner
        },
        Frame::ArrayLiteral(head),
    )
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Literal, items: Items) -> Step {
    let offset = items.span.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != closing(head.form) {
        return failed(ParseError::SyntaxError { offset });
    }
    let span = Span {
        start: head.left.start,
        stop: right.span.stop,
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    publish(
        state,
        Node {
            span,
            context: head.context,
            kind: literal_kind(head.form, items, head.multi_line),
        },
    )
}

pub(super) fn after_elements(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Literal,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Items(items)) => close(src, state, head, items),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.left.stop,
        }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Items, Kind, Parser, Request, StageError, Value};
    use crate::{ItemsRule, LexError, Mode, NodeRule, ParseError, Rule, Span, TokenKind};

    const SPREAD: Rule = Rule::Node(NodeRule::SpreadElement);
    const PROPERTY: Rule = Rule::Node(NodeRule::Property);
    const ARGUMENT: Rule = Rule::Node(NodeRule::Argument);
    const ELEMENT: Rule = Rule::Node(NodeRule::ArrayElement);
    const ELEMENTS: Rule = Rule::Items(ItemsRule::ArrayElements);
    const LITERAL: Rule = Rule::Node(NodeRule::ArrayLiteral);
    const OBJECT: Rule = Rule::Node(NodeRule::ObjectLiteral);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                allow_arrow_return: false,
                decorator: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn only_arguments_restore_in_and_leave_the_decorator_scope() {
        for (rule, depth, allow_in) in
            [(SPREAD, 3, false), (ELEMENT, 4, false), (ARGUMENT, 4, true)]
        {
            let src = b" ... yield,";
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut short, request(depth - 1), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(depth), rule)
            else {
                panic!("expected a spread")
            };
            let node = state.node(p.id).unwrap();
            let Kind::SpreadElement(id) = node.kind else {
                panic!("expected the assignment child")
            };
            assert_eq!((node.span.start, node.span.stop), (1, 10));
            let child = state.node(id).unwrap();
            assert!(matches!(child.kind, Kind::YieldExpression(None, None)));
            assert_eq!((child.span.start, child.span.stop), (5, 10));
            assert_eq!(node.context.allow_arrow_return, allow_in);
            assert!(child.context.allow_arrow_return);
            for item in [node, child] {
                assert_eq!(item.context.allow_in, allow_in);
                assert_ne!(item.context.decorator, allow_in);
                assert!(item.context.yield_context);
            }
            assert_eq!(state.log.checkpoint(), 2);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Ellipsis
            ));
        }
        for (rule, allow_in) in [(ELEMENT, false), (ARGUMENT, true)] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(Value::Node(p)) = probe_incremental(b"yield,", &mut state, request(3), rule)
            else {
                panic!("expected a bare assignment")
            };
            let node = state.node(p.id).unwrap();
            assert!(matches!(node.kind, Kind::YieldExpression(None, None)));
            assert_eq!(node.context.allow_in, allow_in);
            assert_ne!(node.context.decorator, allow_in);
            assert!(node.context.allow_arrow_return);
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn property_spreads_keep_the_context_and_other_heads_retry_before_trivia() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b" ... yield,";
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(3), PROPERTY) else {
            panic!("expected a spread assignment")
        };
        let node = state.node(p.id).unwrap();
        let Kind::SpreadAssignment(id) = node.kind else {
            panic!("expected the assignment child")
        };
        let child = state.node(id).unwrap();
        assert!(!node.context.allow_arrow_return && child.context.allow_arrow_return);
        assert!(matches!(child.kind, Kind::YieldExpression(None, None)));
        assert_eq!((node.span.start, node.span.stop), (1, 10));
        for item in [node, child] {
            assert!(item.context.yield_context && item.context.decorator && !item.context.allow_in);
        }
        let mut state = Parser::empty(Mode::Ts);
        let src = b" /*x*/ name: 1";
        let Step::Call(Rule::Node(NodeRule::GetAccessor), inner, _) =
            enter(src, &mut state, request(2), PROPERTY)
        else {
            panic!("expected a getter probe")
        };
        assert_eq!((inner.depth, inner.pos), (1, 0));
        assert!(inner.context.yield_context && inner.context.decorator && !inner.context.allow_in);
        assert!(matches!(
            probe_incremental(src, &mut state, request(1), PROPERTY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(src, &mut state, request(2), PROPERTY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn elision_keeps_the_pre_trivia_position_and_commits_the_comma() {
        let src = b" /*x*/ ,y";
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(src, &mut state, request(1), SPREAD),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(src, &mut state, request(32), ARGUMENT),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(Value::At(p, stop)) = probe_incremental(src, &mut state, request(1), ELEMENT) else {
            panic!("expected an omitted expression")
        };
        assert_eq!((p.span.start, p.span.stop, stop), (0, 0, 8));
        assert!(matches!(
            state.node(p.id).unwrap().kind,
            Kind::OmittedExpression
        ));
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Comma));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn spread_and_list_pending_restore_the_original_prefix() {
        for (src, rule) in [
            ("p ...x=>{class C{}}", SPREAD),
            ("p ...x=>{class C{}}", PROPERTY),
            ("p ...x=>{class C{}}", ARGUMENT),
            ("p ...x=>{class C{}}", ELEMENT),
            ("p ,yield, ...yield, x=>{class C{}}]", ELEMENTS),
            ("p [x=>{class C{}}]", LITERAL),
            ("p [,,x=>{class C{}}]", LITERAL),
            ("p [yield, ...x=>{class C{}}]", LITERAL),
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let mut q = request(32);
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut state, q, rule),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn bare_elements_stop_before_the_closing_bracket_and_its_trivia() {
        let src = b",yield, ...x, ]";
        let mut state = Parser::empty(Mode::Ts);
        let Ok(Value::Items(items)) = probe_incremental(src, &mut state, request(32), ELEMENTS)
        else {
            panic!("expected an inner array list")
        };
        assert_eq!((items.span.start, items.span.stop), (0, src.len() - 2));
        assert_eq!(items.values.len(), 3);
        assert!(items.trailing_comma);
        assert!(matches!(
            state.node(items.values[0]).unwrap().kind,
            Kind::OmittedExpression
        ));
        let Kind::SpreadElement(id) = state.node(items.values[2]).unwrap().kind else {
            panic!("expected an array spread")
        };
        assert!(matches!(state.node(id).unwrap().kind, Kind::Identifier));
        assert_eq!(state.log.checkpoint(), 6);
    }

    #[test]
    fn spread_cuts_only_a_missing_assignment() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" ... ;";
        let Step::Call(Rule::Node(NodeRule::AssignmentExpression), inner, frame) =
            enter(src, &mut state, request(3), SPREAD)
        else {
            panic!("expected an assignment")
        };
        assert_eq!((inner.depth, inner.pos), (2, 4));
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut state, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 4
            })))
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" ... /*", &mut state, request(3), SPREAD),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 7 }
            )))
        ));
    }

    #[test]
    fn peek_precedes_the_list_and_separators_use_the_previous_stop() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"[/*", &mut state, request(1), LITERAL),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1), ELEMENTS),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(2), ELEMENTS),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        for (src, rule, depth, at) in [
            ("yield  ;]", ELEMENTS, 4, 5),
            ("[yield  ;]", LITERAL, 5, 6),
            ("[...yield  ;]", LITERAL, 6, 9),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(depth), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
            ));
        }
    }

    #[test]
    fn bare_list_past_the_end_still_pays_for_its_first_element() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(1);
        q.pos = 7;
        assert!(matches!(
            probe_incremental(b"", &mut state, q, ELEMENTS),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        q.depth = 2;
        assert!(matches!(
            probe_incremental(b"", &mut state, q, ELEMENTS),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::InvalidPosition { offset: 7 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn object_peeks_before_requesting_properties_and_rewinds_on_pending() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"[]", &mut state, request(1), OBJECT),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(b"{/*", &mut state, request(1), OBJECT),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"{}", &mut state, request(1), OBJECT),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let src = b"p { x: class C {} }";
        let mut state = Parser::empty(Mode::Tsx);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
        let mut q = request(64);
        q.pos = 1;
        assert!(matches!(
            probe_incremental(src, &mut state, q, OBJECT),
            Ok(Value::Node(n)) if n.span.stop == src.len()
        ));
        let mut state = Parser::empty(Mode::Tsx);
        assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
        let Step::Call(Rule::Items(ItemsRule::PropertyList), _, frame) =
            enter(src, &mut state, q, OBJECT)
        else {
            panic!("expected a property list");
        };
        let target = Rule::Node(NodeRule::ClassExpression);
        assert!(matches!(
            resume(src, &mut state, frame, Err(StageError::Pending(target))),
            Step::Done(Err(StageError::Pending(Rule::Node(
                NodeRule::ClassExpression
            ))))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(state.log.token(1).is_none());
    }

    fn with_empty_properties(src: &[u8], state: &mut Parser) -> Step {
        let Step::Call(Rule::Items(ItemsRule::PropertyList), list, frame) =
            enter(src, state, request(2), OBJECT)
        else {
            panic!("expected a property list")
        };
        assert_eq!((list.pos, list.depth), (2, 1));
        assert!(list.context.decorator && !list.context.allow_in);
        let items = Items {
            span: Span {
                start: list.pos,
                stop: list.pos,
            },
            values: Vec::new(),
            trailing_comma: false,
        };
        resume(src, state, frame, Ok(Value::Items(items)))
    }

    #[test]
    fn object_close_uses_braces_and_the_first_property_line_break() {
        for (text, multiline) in [(" { }x", false), (" { /*\n*/ }x", true)] {
            let src = text.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let Step::Done(Ok(Value::Node(p))) = with_empty_properties(src, &mut state) else {
                panic!("expected a closed object")
            };
            let node = state.node(p.id).unwrap();
            let Kind::ObjectLiteralExpression(ref items, line) = node.kind else {
                panic!("expected an object literal")
            };
            assert_eq!((node.span.start, node.span.stop), (1, src.len() - 1));
            assert_eq!((items.span.start, items.span.stop), (2, 2));
            assert_eq!(line, multiline);
            assert_eq!(state.log.checkpoint(), 2);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::LeftBrace
            ));
            assert!(matches!(
                state.log.token(1).unwrap().kind,
                TokenKind::RightBrace
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            with_empty_properties(b" { ]", &mut state),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 2
            })))
        ));
    }

    fn with_final_miss(src: &[u8], state: &mut Parser, count: usize) -> Step {
        let Step::Call(Rule::Items(ItemsRule::ArrayElements), list, outer) =
            enter(src, state, request(6), LITERAL)
        else {
            panic!("expected an inner list")
        };
        assert_eq!(list.depth, 5);
        let mut step = enter(src, state, list, ELEMENTS);
        for index in 0..=count {
            let Step::Call(Rule::Node(NodeRule::ArrayElement), child, frame) = step else {
                panic!("expected an element request")
            };
            assert_eq!(child.depth, 4);
            assert!(child.context.decorator && !child.context.allow_in);
            let reply = if index == count {
                Err(StageError::Parse(ParseError::Miss))
            } else {
                probe_incremental(src, state, child, ELEMENT)
            };
            step = resume(src, state, frame, reply);
        }
        let Step::Done(Ok(Value::Items(items))) = step else {
            panic!("expected bare items")
        };
        assert_eq!(items.span.start, list.pos);
        assert_eq!(items.values.len(), count);
        resume(src, state, outer, Ok(Value::Items(items)))
    }

    #[test]
    fn closing_preserves_the_inner_range_trailing_comma_and_first_line_break() {
        for (text, count, trailing, multiline, tokens) in [
            (" [ ]x", 0, false, false, 2),
            (" [\n]x", 0, false, true, 2),
            (" [,, ]x", 2, true, false, 4),
            (" [x, ...y, ]x", 2, true, false, 7),
            (" [async x=>x, ]x", 1, true, false, 7),
            (" [yield ]x", 1, false, false, 3),
            (" [yield, ...yield ]x", 2, false, false, 6),
            (" [/*\n*/, ]x", 1, true, true, 3),
            (" [yield,\n, ...yield ]x", 3, false, false, 7),
            (" [\n...yield,,yield, ]x", 3, true, true, 8),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = text.as_bytes();
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(32), LITERAL)
            else {
                panic!("expected a closed array")
            };
            let node = state.node(p.id).unwrap();
            let Kind::ArrayLiteralExpression(ref items, line) = node.kind else {
                panic!("expected an array literal")
            };
            assert_eq!((node.span.start, node.span.stop), (1, src.len() - 1));
            assert_eq!((items.span.start, items.span.stop), (2, src.len() - 3));
            assert_eq!(items.values.len(), count);
            assert_eq!(items.trailing_comma, trailing);
            assert_eq!(line, multiline);
            assert_eq!(state.log.checkpoint(), tokens);
            assert!(matches!(
                state.log.token(tokens - 1).unwrap().kind,
                TokenKind::RightBracket
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            with_final_miss(b" [ ,  )", &mut state, 1),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 4
            })))
        ));
    }
}
