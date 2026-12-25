use super::cursor::{self, Read};
use super::list::{self, Head};
use super::{Frame, Reply, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Flavor {
    Ordinary,
    Tagged,
    Type,
}

fn span_rule(flavor: Flavor) -> NodeRule {
    match flavor {
        Flavor::Ordinary => NodeRule::TemplateSpan,
        Flavor::Tagged => NodeRule::TaggedTemplateSpan,
        Flavor::Type => NodeRule::TemplateTypeSpan,
    }
}

fn next_span(flavor: Flavor, head: NodeId, spans: Head) -> Step {
    let child = Request {
        pos: spans.items.span.stop,
        depth: spans.depth,
        context: spans.context,
    };
    Step::Call(
        Rule::Node(span_rule(flavor)),
        child,
        Frame::TemplateSpans(flavor, head, spans),
    )
}

pub(super) fn start(
    src: Input<'_, '_>,
    state: &mut Parser,
    inner: Request,
    flavor: Flavor,
) -> Step {
    let goal = match flavor {
        Flavor::Ordinary | Flavor::Type => Goal::TemplateStart,
        Flavor::Tagged => Goal::Normal,
    };
    let token = match scan(src, inner.pos, goal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if token.kind == TokenKind::NoSubstitutionTemplateLiteral && !matches!(flavor, Flavor::Type) {
        return match record(
            state,
            inner.context,
            token,
            Kind::NoSubstitutionTemplateLiteral,
        ) {
            Ok(node) => Step::Done(Ok(Value::Node(node))),
            Err(e) => failed(e),
        };
    }
    if token.kind != TokenKind::TemplateHead {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    match record(state, inner.context, token, Kind::TemplateHead) {
        Ok(head) => next_span(flavor, head.id, list::begin(saved, inner, head.span)),
        Err(e) => failed(e),
    }
}

pub(super) fn span(inner: Request, flavor: Flavor) -> Step {
    let target = match flavor {
        Flavor::Ordinary | Flavor::Tagged => NodeRule::Expression,
        Flavor::Type => NodeRule::Type,
    };
    let context = match flavor {
        Flavor::Ordinary | Flavor::Tagged => Context {
            allow_in: true,
            ..inner.context
        },
        Flavor::Type => inner.context,
    };
    Step::Call(
        Rule::Node(target),
        Request { context, ..inner },
        Frame::TemplateChild(flavor, inner.context),
    )
}

fn continuation(
    src: Input<'_, '_>,
    state: &mut Parser,
    flavor: Flavor,
    context: Context,
    child: Read,
) -> Step {
    let goal = match flavor {
        Flavor::Ordinary | Flavor::Type => Goal::TemplateContinuation,
        Flavor::Tagged => Goal::TaggedTemplateContinuation,
    };
    let offset = child.stop;
    let token = match scan(src, offset, goal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let kind = if token.kind == TokenKind::TemplateMiddle {
        Kind::TemplateMiddle
    } else if token.kind == TokenKind::TemplateTail {
        Kind::TemplateTail
    } else {
        return failed(ParseError::SyntaxError { offset });
    };
    let literal = match record(state, context, token, kind) {
        Ok(node) => node,
        Err(e) => return failed(e),
    };
    let kind = match flavor {
        Flavor::Ordinary | Flavor::Tagged => Kind::TemplateSpan(child.node.id, literal.id),
        Flavor::Type => Kind::TemplateLiteralTypeSpan(child.node.id, literal.id),
    };
    publish(
        state,
        Node {
            span: Span {
                start: child.node.span.start,
                stop: literal.span.stop,
            },
            context,
            kind,
        },
    )
}

pub(super) fn after_child(
    src: Input<'_, '_>,
    state: &mut Parser,
    flavor: Flavor,
    context: Context,
    reply: Reply,
) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(child) => continuation(src, state, flavor, context, child),
            None => Step::Done(Ok(x)),
        },
        other => Step::Done(other),
    }
}

fn is_tail(state: &Parser, id: NodeId) -> bool {
    let Some(span) = state.node(id) else {
        return false;
    };
    let (Kind::TemplateSpan(_, lit) | Kind::TemplateLiteralTypeSpan(_, lit)) = span.kind else {
        return false;
    };
    let Some(node) = state.node(lit) else {
        return false;
    };
    matches!(node.kind, Kind::TemplateTail)
}

fn finish(state: &mut Parser, flavor: Flavor, head: NodeId, spans: Head) -> Step {
    let span = Span {
        start: spans.start,
        stop: spans.items.span.stop,
    };
    let kind = match flavor {
        Flavor::Ordinary | Flavor::Tagged => Kind::TemplateExpression(head, spans.items),
        Flavor::Type => Kind::TemplateLiteralType(head, spans.items),
    };
    publish(
        state,
        Node {
            span,
            context: spans.context,
            kind,
        },
    )
}

pub(super) fn after_span(
    state: &mut Parser,
    flavor: Flavor,
    head: NodeId,
    spans: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => {
            let next = list::append(spans, item, item.span.stop, false);
            if is_tail(state, item.id) {
                finish(state, flavor, head, next)
            } else {
                next_span(flavor, head, next)
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: spans.items.span.stop,
        }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(spans.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Items, Kind, Parser, Request, StageError, Value};
    use crate::{Goal, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};
    use core::mem::discriminant;

    const ORDINARY: Rule = Rule::Node(NodeRule::TemplateExpression);
    const TAGGED: Rule = Rule::Node(NodeRule::TaggedTemplate);
    const TYPE: Rule = Rule::Node(NodeRule::TemplateLiteralType);
    const TYPE_SPAN: Rule = Rule::Node(NodeRule::TemplateTypeSpan);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                decorator: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn plain_literals_belong_only_to_expression_templates() {
        for (rule, goal) in [(ORDINARY, Goal::TemplateStart), (TAGGED, Goal::Normal)] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(Value::Node(p)) = probe_incremental(b" `lit`x", &mut state, request(1), rule)
            else {
                panic!("expected a plain literal")
            };
            assert_eq!((p.span.start, p.span.stop), (1, 6));
            assert!(matches!(
                state.node(p.id).unwrap().kind,
                Kind::NoSubstitutionTemplateLiteral
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let first = state.log.token(0).unwrap();
            assert_eq!(discriminant(&first.goal), discriminant(&goal));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"`lit`", &mut state, request(1), TYPE),
            Err(StageError::Parse(ParseError::Miss))
        ));
        for rule in [ORDINARY, TAGGED, TYPE] {
            assert!(matches!(
                probe_incremental(b"x", &mut state, request(1), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
    }

    fn check_template_spans(state: &Parser, spans: &Items) {
        assert_eq!((spans.span.start, spans.span.stop), (5, 30));
        assert!(!spans.trailing_comma);
        assert_eq!(spans.values.len(), 2);
        for (index, start, brace, stop) in [(0, 6, 12, 16), (1, 16, 27, 30)] {
            let item = state.node(spans.values[index]).unwrap();
            let Kind::TemplateSpan(child, text) = item.kind else {
                panic!("expected a substitution")
            };
            assert_eq!((item.span.start, item.span.stop), (start, stop));
            assert!(item.context.decorator && !item.context.allow_in);
            let child = state.node(child).unwrap();
            assert!(!child.context.decorator && child.context.allow_in);
            let literal = state.node(text).unwrap();
            assert_eq!((literal.span.start, literal.span.stop), (brace, stop));
            assert!(literal.context.decorator && !literal.context.allow_in);
            assert_eq!(matches!(literal.kind, Kind::TemplateTail), index == 1);
        }
    }

    #[test]
    fn substitutions_keep_inner_ranges_and_scoped_children() {
        let src = b" `a${ yield }b${yield,yield}c`;";
        for (rule, goal) in [
            (ORDINARY, Goal::TemplateContinuation),
            (TAGGED, Goal::TaggedTemplateContinuation),
        ] {
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut short, request(4), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(5), rule) else {
                panic!("expected a template expression")
            };
            let root = state.node(p.id).unwrap();
            let Kind::TemplateExpression(head, ref spans) = root.kind else {
                panic!("expected a list of spans")
            };
            assert_eq!((root.span.start, root.span.stop), (1, 30));
            assert!(root.context.decorator && !root.context.allow_in);
            let first = state.node(head).unwrap();
            assert!(matches!(first.kind, Kind::TemplateHead));
            assert_eq!((first.span.start, first.span.stop), (1, 5));
            check_template_spans(&state, spans);
            assert_eq!(state.log.checkpoint(), 7);
            for index in [2, 6] {
                let token = state.log.token(index).unwrap();
                assert_eq!(discriminant(&token.goal), discriminant(&goal));
            }
        }
    }

    #[test]
    fn tagging_tolerates_invalid_escapes_in_each_fragment() {
        for (src, at) in [
            (r"`\8`", 1),
            (r"`\8${yield}`", 1),
            (r"`${yield}\8${yield}`", 9),
            (r"`${yield}\8`", 9),
        ] {
            let mut strict = Parser::empty(Mode::Ts);
            let src = src.as_bytes();
            assert!(matches!(
                probe_incremental(src, &mut strict, request(5), ORDINARY),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::NonOctalDecimalEscape { offset }
                ))) if offset == at
            ));
            let mut tagged = Parser::empty(Mode::Ts);
            assert!(probe_incremental(src, &mut tagged, request(5), TAGGED).is_ok());
        }
    }

    #[test]
    fn pending_child_rewinds_head_and_previous_spans() {
        for (src, rule, depth, expected) in [
            (
                "p `a${v=>{class C{}}}`",
                ORDINARY,
                32,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p `${yield}a${v=>{class C{}}}`",
                TAGGED,
                32,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p `a${number}${{[K in T]: U; get x(){class C{}}}}`",
                TYPE,
                64,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p {[K in T]: U; get x(){class C{}}}}`",
                TYPE_SPAN,
                64,
                NodeRule::ExportedDeclaration,
            ),
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let mut q = request(depth);
            q.pos = 1;
            let Err(StageError::Pending(Rule::Node(target))) =
                suspend_declaration(src, &mut state, q, rule)
            else {
                panic!("expected an unavailable child")
            };
            assert_eq!(discriminant(&target), discriminant(&expected));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn continuation_scans_after_the_entire_child_range() {
        let src = b"[x]}tail`";
        for kind in [
            NodeRule::TemplateSpan,
            NodeRule::TaggedTemplateSpan,
            NodeRule::TemplateTypeSpan,
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let Step::Call(_, q, frame) = enter(src, &mut state, request(64), Rule::Node(kind))
            else {
                panic!("expected a substitution")
            };
            let child = probe_incremental(src, &mut state, q, Rule::Node(NodeRule::ElementAccess));
            assert!(matches!(child, Ok(Value::At(p, 3)) if p.span.stop == 2));
            let Step::Done(Ok(Value::Node(p))) = resume(src, &mut state, frame, child) else {
                panic!("expected a closed span")
            };
            let n = state.node(p.id).unwrap();
            assert_eq!((n.span.start, n.span.stop), (1, src.len()));
            let (Kind::TemplateSpan(id, tail) | Kind::TemplateLiteralTypeSpan(id, tail)) = n.kind
            else {
                panic!("expected a template span")
            };
            assert_eq!(state.node(id).unwrap().span.stop, 2);
            assert_eq!(state.node(tail).unwrap().span.start, 3);
            assert_eq!(state.log.checkpoint(), 4);
        }
    }

    #[test]
    fn standalone_spans_end_after_one_fragment_or_cut_at_the_child_end() {
        for rule in [
            Rule::Node(NodeRule::TemplateSpan),
            Rule::Node(NodeRule::TaggedTemplateSpan),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = b"yield }a${x";
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(4), rule) else {
                panic!("expected a middle fragment")
            };
            assert_eq!(p.span.stop, 10);
            assert!(matches!(
                state.log.token(1).unwrap().kind,
                TokenKind::TemplateMiddle
            ));
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"yield  ;", &mut state, request(4), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 5 }))
            ));
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"yield}x", &mut state, request(4), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedTemplate { offset: 7 }
                )))
            ));
        }
    }

    fn with_keyword_types(src: &[u8], state: &mut Parser) -> Step {
        let mut step = enter(src, state, request(3), TYPE);
        loop {
            let (span, outer) = match step {
                Step::Done(_) => return step,
                Step::Call(Rule::Node(NodeRule::TemplateTypeSpan), child, frame) => (child, frame),
                Step::Call(..) | Step::Doc(..) => panic!("expected a type span"),
            };
            assert_eq!(span.depth, 2);
            let Step::Call(Rule::Node(NodeRule::Type), target, frame) =
                enter(src, state, span, TYPE_SPAN)
            else {
                panic!("expected a type call")
            };
            assert_eq!(target.depth, 1);
            assert!(target.context.decorator && !target.context.allow_in);
            let keyword = Rule::Node(NodeRule::KeywordType);
            let child = probe_incremental(src, state, target, keyword);
            let Step::Done(reply) = resume(src, state, frame, child) else {
                panic!("expected a complete span")
            };
            step = resume(src, state, outer, reply);
        }
    }

    #[test]
    fn type_spans_retain_the_outer_scope_and_cut_a_miss_after_each_opener() {
        let src = b"`${number}x${string}`";
        let mut state = Parser::empty(Mode::Ts);
        let Step::Done(Ok(Value::Node(p))) = with_keyword_types(src, &mut state) else {
            panic!("expected a template literal type")
        };
        let Kind::TemplateLiteralType(_, ref spans) = state.node(p.id).unwrap().kind else {
            panic!("expected type spans")
        };
        assert_eq!((spans.span.start, spans.span.stop), (3, src.len()));
        assert_eq!(spans.values.len(), 2);
        for id in &spans.values {
            let item = state.node(*id).unwrap();
            assert!(matches!(item.kind, Kind::TemplateLiteralTypeSpan(..)));
            assert!(!item.context.allow_in);
        }
        for (src, at) in [("`${  !}`", 3), ("`${number}x${ !}`", 13)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                with_keyword_types(src.as_bytes(), &mut state),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset }))) if offset == at
            ));
        }
    }

    #[test]
    fn repeated_substitutions_keep_the_same_child_depth() {
        let mut src = b"`".to_vec();
        for _ in 0..512 {
            src.extend_from_slice(b"${yield}");
        }
        src.push(b'`');
        let mut state = Parser::empty(Mode::Ts);
        let Ok(Value::Node(p)) = probe_incremental(&src, &mut state, request(5), ORDINARY) else {
            panic!("expected a flat list of spans")
        };
        let Kind::TemplateExpression(_, ref spans) = state.node(p.id).unwrap().kind else {
            panic!("expected an expression template")
        };
        assert_eq!(p.span.stop, src.len());
        assert_eq!(spans.values.len(), 512);
        assert_eq!(state.log.checkpoint(), 1025);
    }
}
