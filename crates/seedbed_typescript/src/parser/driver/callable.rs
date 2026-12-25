use crate::parser::reader::{Input, scan};
use alloc::boxed::Box;
use alloc::vec::Vec;

use super::{Frame, Reply, Step, annotation, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::names;
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::rule::{DelimitedRule, ItemsRule, NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
}

#[derive(Clone, Copy)]
pub(super) enum Origin {
    Function,
    Constructor(Option<NodeId>),
}

pub(super) struct Head {
    lead: Lead,
    origin: Origin,
    start: usize,
    anchor: usize,
    types: Option<Items>,
}

pub(super) struct Tail {
    head: Head,
    parameters: Items,
}

pub(super) enum Phase {
    Types(Head),
    Modifiers(Lead, usize),
    Binding(Lead, usize),
    Parameters(Head),
    Result(Tail, usize),
}

fn publish_result(state: &mut Parser, tail: Tail, result: Parsed) -> Step {
    let head = tail.head;
    let kind = match head.origin {
        Origin::Function => Kind::FunctionType {
            type_parameters: head.types,
            parameters: tail.parameters,
            result: result.id,
        },
        Origin::Constructor(modifier) => Kind::ConstructorType {
            pos: head.lead.q.pos,
            modifier,
            type_parameters: head.types,
            parameters: tail.parameters,
            result: result.id,
        },
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: result.span.stop,
            },
            context: head.lead.q.context,
            kind,
        },
    )
}

fn probe_operand(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: Tail,
    pos: usize,
    anchor: usize,
) -> Step {
    let q = tail.head.lead.q;
    let child = Request {
        pos,
        depth: q.depth,
        context: Context {
            allow_conditional_type: true,
            ..q.context
        },
    };
    let next = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if annotation::boundary(next.kind) {
        return match annotation::missing(state, child) {
            Step::Done(Ok(Value::Node(n))) => publish_result(state, tail, n),
            other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
        };
    }
    Step::Call(
        Rule::Node(NodeRule::TypeOrPredicate),
        child,
        Frame::Callable(Box::new(Phase::Result(tail, anchor))),
    )
}

fn result(src: Input<'_, '_>, state: &mut Parser, tail: Tail, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let q = tail.head.lead.q;
    if q.context.type_probe {
        if t.kind == TokenKind::Arrow {
            let stop = t.span.stop;
            if let Err(e) = state.log.push(t) {
                return failed(e);
            }
            return probe_operand(src, state, tail, stop, pos);
        }
        return probe_operand(src, state, tail, pos, pos);
    }
    if t.kind != TokenKind::Arrow {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let anchor = tail.head.anchor;
    Step::Call(
        Rule::Node(NodeRule::SignatureReturn),
        Request { pos, ..q },
        Frame::Callable(Box::new(Phase::Result(tail, anchor))),
    )
}

fn parameters(head: Head, pos: usize) -> Step {
    let q = head.lead.q;
    let context = Context {
        yield_context: false,
        await_context: false,
        parameter_outer_await: q.context.await_context,
        allow_arrow_return: true,
        declaration_export: None,
        async_modifier: false,
        ..q.context
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::ParameterList),
        Request { pos, context, ..q },
        Frame::Callable(Box::new(Phase::Parameters(head))),
    )
}

fn prefixed(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind == TokenKind::LeftParen {
        return parameters(head, pos);
    }
    if !head.lead.q.context.type_probe {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let parameters = Items {
        span: Span {
            start: pos,
            stop: pos,
        },
        values: Vec::new(),
        trailing_comma: false,
    };
    result(src, state, Tail { head, parameters }, pos)
}

fn suffix(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if t.kind == TokenKind::Colon
        || t.kind == TokenKind::Comma
        || t.kind == TokenKind::Question
        || t.kind == TokenKind::Equal
    {
        return true;
    }
    if t.kind != TokenKind::RightParen {
        return false;
    }
    match scan(src, t.span.stop, Goal::Normal, mode) {
        Ok(next) => next.kind == TokenKind::Arrow,
        Err(_) => false,
    }
}

fn selected(state: &mut Parser, lead: Lead, accept: bool) -> Step {
    state.log.rewind(lead.saved);
    if !accept {
        return failed(ParseError::Miss);
    }
    let pos = lead.q.pos;
    parameters(
        Head {
            lead,
            origin: Origin::Function,
            start: pos,
            anchor: pos,
            types: None,
        },
        pos,
    )
}

fn speculative(state: &mut Parser, lead: Lead, err: &StageError) -> Step {
    match *err {
        StageError::Pending(target) => pending(state, lead.saved, target),
        StageError::Parse(e) => {
            state.log.rewind(lead.saved);
            if matches!(e, ParseError::Exhausted | ParseError::TooLarge) {
                failed(e)
            } else {
                failed(ParseError::Miss)
            }
        }
    }
}

fn name(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize) -> Step {
    let Ok(t) = scan(src, pos, Goal::Normal, state.mode) else {
        return selected(state, lead, false);
    };
    if t.kind == TokenKind::KwThis {
        let accept = suffix(src, state.mode, t.span.stop);
        return selected(state, lead, accept);
    }
    let base = names::checkpoint(state);
    Step::Call(
        Rule::Node(NodeRule::BindingName),
        Request { pos, ..lead.q },
        Frame::Callable(Box::new(Phase::Binding(lead, base))),
    )
}

fn look(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    let Ok(left) = scan(src, lead.q.pos, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    let pos = left.span.stop;
    let Ok(t) = scan(src, pos, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if t.kind == TokenKind::RightParen || t.kind == TokenKind::Ellipsis {
        return selected(state, lead, true);
    }
    let q = lead.q;
    let context = Context {
        type_probe: true,
        ..q.context
    };
    Step::Call(
        Rule::Items(ItemsRule::ModifierList),
        Request { pos, context, ..q },
        Frame::Callable(Box::new(Phase::Modifiers(lead, pos))),
    )
}

fn types(head: Head) -> Step {
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeParameters),
        Request {
            pos: head.anchor,
            ..head.lead.q
        },
        Frame::Callable(Box::new(Phase::Types(head))),
    )
}

pub(super) fn function(state: &Parser, q: Request) -> Step {
    types(Head {
        lead: Lead {
            q,
            saved: state.log.checkpoint(),
        },
        origin: Origin::Function,
        start: q.pos,
        anchor: q.pos,
        types: None,
    })
}

fn constructor_keyword(
    state: &mut Parser,
    lead: Lead,
    modifier: Option<NodeId>,
    start: usize,
    kw: Token,
) -> Step {
    if invalid_escape(lead.q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let anchor = kw.span.stop;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    types(Head {
        lead,
        origin: Origin::Constructor(modifier),
        start,
        anchor,
        types: None,
    })
}

pub(super) fn construct(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let first = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let lead = Lead {
        q,
        saved: state.log.checkpoint(),
    };
    let start = first.span.start;
    if first.kind == TokenKind::KwNew {
        return constructor_keyword(state, lead, None, start, first);
    }
    if first.kind != TokenKind::KwAbstract {
        return failed(ParseError::Miss);
    }
    let Ok(kw) = scan(src, first.span.stop, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if kw.kind != TokenKind::KwNew {
        return failed(ParseError::Miss);
    }
    if invalid_escape(q.context, first.flags) {
        return failed(ParseError::SyntaxError { offset: start });
    }
    let kind = Kind::Modifier(TokenKind::KwAbstract);
    match record(state, q.context, first, kind) {
        Ok(m) => constructor_keyword(state, lead, Some(m.id), start, kw),
        Err(e) => failed(e),
    }
}

fn after_types(src: Input<'_, '_>, state: &mut Parser, mut head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, ts)) => {
            if matches!(head.origin, Origin::Function) {
                head.start = span.start;
                head.anchor = span.stop;
            }
            head.types = Some(ts);
            prefixed(src, state, head, span.stop)
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            if matches!(head.origin, Origin::Function) {
                return look(src, state, head.lead);
            }
            let pos = head.anchor;
            prefixed(src, state, head, pos)
        }
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}

fn after_parameters(src: Input<'_, '_>, state: &mut Parser, mut head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, ps)) => {
            if matches!(head.origin, Origin::Function) && head.types.is_none() {
                head.start = span.start;
            }
            let tail = Tail {
                head,
                parameters: ps,
            };
            result(src, state, tail, span.stop)
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.anchor,
        }),
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Types(head) => after_types(src, state, head, reply),
        Phase::Modifiers(lead, pos) => match reply {
            Ok(Value::Items(mods)) => name(src, state, lead, mods.span.stop),
            Err(StageError::Parse(ParseError::Miss)) => name(src, state, lead, pos),
            Err(e) => speculative(state, lead, &e),
            other => Step::Done(other),
        },
        Phase::Binding(lead, base) => match reply {
            Ok(Value::Node(n)) => {
                let accept = (!lead.q.context.type_probe || names::complete(state, base, n.id))
                    && suffix(src, state.mode, n.span.stop);
                selected(state, lead, accept)
            }
            Err(e) => speculative(state, lead, &e),
            other => Step::Done(other),
        },
        Phase::Parameters(head) => after_parameters(src, state, head, reply),
        Phase::Result(tail, anchor) => match reply {
            Ok(value) => match cursor::unpack(&value) {
                Some(item) => cursor::carry(publish_result(state, tail, item.node), item.stop),
                None => Step::Done(Ok(value)),
            },
            Err(StageError::Parse(ParseError::Miss)) => {
                failed(ParseError::SyntaxError { offset: anchor })
            }
            Err(StageError::Pending(target)) => pending(state, tail.head.lead.saved, target),
            other => Step::Done(other),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Goal, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const FUNCTION: Rule = Rule::Node(NodeRule::FunctionType);
    const CONSTRUCTOR: Rule = Rule::Node(NodeRule::ConstructorType);
    const KEYWORD: Rule = Rule::Node(NodeRule::KeywordType);

    fn request(probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                type_probe: probe,
                yield_context: true,
                await_context: true,
                allow_arrow_return: false,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    fn check_result_context(q: Request) {
        assert!(q.context.allow_conditional_type);
        assert!(q.context.await_context && q.context.yield_context);
    }

    fn signature(src: &[u8], s: &mut Parser, q: Request) -> Step {
        assert!(!q.context.type_probe && !q.context.allow_conditional_type);
        let target = Rule::Node(NodeRule::SignatureReturn);
        let Step::Call(Rule::Node(NodeRule::TypeOrPredicate), child, frame) =
            enter(src, s, q, target)
        else {
            panic!("expected an arrow")
        };
        assert_eq!(child.depth + 1, q.depth);
        check_result_context(child);
        let answer = probe_incremental(src, s, child, KEYWORD);
        resume(src, s, frame, answer)
    }

    fn primitive(src: &[u8], s: &mut Parser, q: Request, rule: Rule) -> Step {
        let mut step = enter(src, s, q, rule);
        while let Step::Call(target, child, frame) = step {
            assert_eq!(child.depth + 1, q.depth);
            if matches!(target, Rule::Delimited(DelimitedRule::ParameterList)) {
                assert!(child.context.parameter_outer_await);
                assert!(child.context.allow_arrow_return);
                assert!(!child.context.yield_context && !child.context.await_context);
            }
            let answer = if matches!(target, Rule::Node(NodeRule::SignatureReturn)) {
                signature(src, s, child)
            } else if matches!(target, Rule::Node(NodeRule::TypeOrPredicate)) {
                assert!(child.context.type_probe);
                check_result_context(child);
                Step::Done(probe_incremental(src, s, child, KEYWORD))
            } else {
                Step::Done(probe_incremental(src, s, child, target))
            };
            let Step::Done(reply) = answer else {
                panic!("expected a completed signature")
            };
            step = resume(src, s, frame, reply);
        }
        step
    }

    #[test]
    fn function_types_probe_without_duplicating_modifiers_names_or_delimiters() {
        for (text, generic, count, trailing) in [
            ("  () => number", false, 4, false),
            ("  (readonly x) => number", false, 6, false),
            ("  ([x]) => number", false, 7, false),
            ("  <T,>(x,) => number", true, 10, true),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Step::Done(Ok(Value::Node(n))) =
                primitive(text.as_bytes(), &mut s, request(false), FUNCTION)
            else {
                panic!("expected a function type in {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (2, text.len()));
            let root = s.node(n.id).unwrap();
            let Kind::FunctionType {
                ref type_parameters,
                ref parameters,
                result,
            } = root.kind
            else {
                panic!("expected a function type")
            };
            assert!(root.context.await_context && root.context.yield_context);
            assert!(!root.context.allow_conditional_type);
            assert_eq!(generic, type_parameters.is_some());
            assert_eq!(parameters.trailing_comma, trailing);
            assert!(s.node(result).unwrap().context.allow_conditional_type);
            assert_eq!(s.log.checkpoint(), count);
            assert!(matches!(
                s.log.token(count - 2).unwrap().kind,
                TokenKind::Arrow
            ));
        }
    }

    #[test]
    fn constructors_retain_the_abstract_range_and_distinguish_omitted_types() {
        for (text, is_abstract, generic) in [
            ("  new () => void", false, false),
            ("  new <T>(x) => void", false, true),
            ("  abstract\nnew () => void", true, false),
            ("  abstract new <T>() => void", true, true),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let Step::Done(Ok(Value::Node(n))) =
                primitive(text.as_bytes(), &mut s, request(false), CONSTRUCTOR)
            else {
                panic!("expected a constructor type in {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (2, text.len()));
            let Kind::ConstructorType {
                pos,
                modifier,
                ref type_parameters,
                result,
                ..
            } = s.node(n.id).unwrap().kind
            else {
                panic!("expected a constructor type")
            };
            assert_eq!(pos, 0);
            assert_eq!(modifier.is_some(), is_abstract);
            assert_eq!(type_parameters.is_some(), generic);
            assert!(matches!(
                s.node(result).unwrap().kind,
                Kind::KeywordType(TokenKind::KwVoid)
            ));
            if let Some(id) = modifier {
                let m = s.node(id).unwrap();
                assert_eq!((m.span.start, m.span.stop), (2, 10));
                assert!(matches!(m.kind, Kind::Modifier(TokenKind::KwAbstract)));
                assert!(matches!(s.log.token(1).unwrap().kind, TokenKind::KwNew));
            }
            if generic {
                let angle = s.log.token(3 + usize::from(is_abstract)).unwrap();
                assert!(matches!(angle.goal, Goal::TypeDelimiter));
            }
        }
    }

    #[test]
    fn result_probes_permit_a_missing_list_arrow_or_type_after_a_prefix() {
        for (rule, text, stop, count) in [
            (FUNCTION, "<T>,", 3, 3),
            (CONSTRUCTOR, "new=>,", 5, 2),
            (CONSTRUCTOR, "new <T> >>=", 7, 4),
            (FUNCTION, "() => >", 5, 3),
            (FUNCTION, "(),", 2, 2),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(true), rule)
            else {
                panic!("expected a recovered callable in {text}")
            };
            assert_eq!(n.span.stop, stop);
            let root = s.node(n.id).unwrap();
            let (Kind::FunctionType {
                result,
                ref parameters,
                ..
            }
            | Kind::ConstructorType {
                result,
                ref parameters,
                ..
            }) = root.kind
            else {
                panic!("expected a callable")
            };
            assert!(parameters.values.is_empty());
            assert_eq!(parameters.span.start, parameters.span.stop);
            let missing = s.node(result).unwrap();
            assert!(matches!(missing.kind, Kind::MissingTypeReference));
            assert_eq!((missing.span.start, missing.span.stop), (stop, stop));
            assert!(missing.context.allow_conditional_type && missing.context.type_probe);
            assert_eq!(s.log.checkpoint(), count);
        }
        let mut s = Parser::empty(Mode::Tsx);
        let text = br"\u0061bstract n\u0065w () number";
        assert!(matches!(
            primitive(text, &mut s, request(true), CONSTRUCTOR),
            Step::Done(Ok(Value::Node(_)))
        ));
    }

    #[test]
    fn speculation_rewinds_incomplete_binding_patterns_and_skipped_modifiers() {
        for text in [
            "(x)",
            "(public x)",
            "(public ...x)=>number",
            "([x=])=>number",
            "({x=})=>number",
            "(/*",
            "(x) /*",
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(true), FUNCTION),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn constructors_validate_escapes_only_after_recognizing_the_pair() {
        for text in ["abstract /*", r"\u0061bstract X", "public new"] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(false), CONSTRUCTOR),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
        for (text, at) in [
            (r"\u0061bstract new", 0),
            (r"abstract n\u0065w", 9),
            (r"n\u0065w", 0),
            ("new /* */ X", 10),
            ("new <T> ;", 8),
            ("new (x)   ;", 10),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(false), CONSTRUCTOR),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
            ));
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"/*", &mut s, request(false), CONSTRUCTOR),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
    }

    #[test]
    fn probe_cut_precedes_the_optional_arrow_and_pending_restores_the_original_prefix() {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            primitive(b"new () => other", &mut s, request(true), CONSTRUCTOR),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 6
            })))
        ));
        for (rule, text, probe) in [
            (
                FUNCTION,
                "p (public x)=>{[K in T]: U; get x(){class C{}}}",
                false,
            ),
            (
                FUNCTION,
                "p <T>(x)=>{[K in T]: U; get x(){class C{}}}",
                true,
            ),
            (
                CONSTRUCTOR,
                "p abstract new <T>(x)=>{[K in T]: U; get x(){class C{}}}",
                false,
            ),
            (
                CONSTRUCTOR,
                "p new ()=>{[K in T]: U; get x(){class C{}}}",
                true,
            ),
        ] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(probe);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut s, q, name).is_ok());
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut s, q, rule),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            assert_eq!(s.log.token(0).unwrap().span.stop, 1);
            assert!(s.log.token(1).is_none());
        }
    }

    #[test]
    fn binding_lookahead_discards_its_trace_and_preserves_resource_failures() {
        for issue in [
            StageError::Parse(ParseError::SyntaxError { offset: 8 }),
            StageError::Parse(ParseError::Exhausted),
            StageError::Pending(Rule::Node(NodeRule::TypeQuery)),
        ] {
            let src = b"(public x)=>number";
            let mut s = Parser::empty(Mode::Ts);
            let Step::Call(Rule::Delimited(DelimitedRule::TypeParameters), _, types) =
                enter(src, &mut s, request(false), FUNCTION)
            else {
                panic!("expected the generic alternative")
            };
            let miss = Err(StageError::Parse(ParseError::Miss));
            let Step::Call(target, child, mods) = resume(src, &mut s, types, miss) else {
                panic!("expected a modifier probe")
            };
            assert!(child.context.type_probe);
            let answer = probe_incremental(src, &mut s, child, target);
            let Step::Call(Rule::Node(NodeRule::BindingName), q, binding) =
                resume(src, &mut s, mods, answer)
            else {
                panic!("expected a binding")
            };
            assert_eq!(q.pos, 7);
            assert!(!q.context.type_probe);
            assert_eq!(s.log.checkpoint(), 1);
            let syntax = matches!(issue, StageError::Parse(ParseError::SyntaxError { .. }));
            let pending = matches!(issue, StageError::Pending(_));
            let reply = resume(src, &mut s, binding, Err(issue));
            if syntax {
                assert!(matches!(
                    reply,
                    Step::Done(Err(StageError::Parse(ParseError::Miss)))
                ));
            } else if pending {
                assert!(matches!(
                    reply,
                    Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery))))
                ));
            } else {
                assert!(matches!(
                    reply,
                    Step::Done(Err(StageError::Parse(ParseError::Exhausted)))
                ));
            }
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn the_first_child_spends_depth_even_when_no_parameters_follow() {
        let mut q = request(false);
        q.depth = 1;
        for (rule, text) in [(FUNCTION, "number"), (CONSTRUCTOR, "new X")] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, q, rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
    }
}
