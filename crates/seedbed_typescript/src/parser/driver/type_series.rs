use super::{
    Frame, Reply, Step, TypeFrame, annotation, cursor, failed, list, pending, publish,
    type_operator,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Level {
    Intersection,
    Union,
}

pub(super) struct Head {
    level: Level,
    list: list::Head,
    start: Option<usize>,
}

#[derive(Clone, Copy)]
pub(super) enum Phase {
    First,
    Function(usize),
    Constructor(usize),
    Member(usize),
}

fn separator(level: Level) -> TokenKind {
    match level {
        Level::Intersection => TokenKind::Ampersand,
        Level::Union => TokenKind::Bar,
    }
}

fn member(level: Level) -> NodeRule {
    match level {
        Level::Intersection => NodeRule::TypeOperator,
        Level::Union => NodeRule::IntersectionType,
    }
}

fn request(head: Head, pos: usize, target: NodeRule, phase: Phase) -> Step {
    let child = Request {
        pos,
        depth: head.list.depth,
        context: head.list.context,
    };
    Step::Call(
        Rule::Node(target),
        child,
        Frame::Types(Box::new(TypeFrame::Series(head, phase))),
    )
}

fn separate(state: &mut Parser, head: Head, op: Token) -> Step {
    let pos = op.span.stop;
    if let Err(e) = state.log.push(op) {
        return failed(e);
    }
    request(head, pos, NodeRule::FunctionType, Phase::Function(pos))
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request, level: Level) -> Step {
    let token = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let cursor = Span {
        start: inner.pos,
        stop: inner.pos,
    };
    let list = list::begin(state.log.checkpoint(), inner, cursor);
    if token.kind == separator(level) {
        let start = Some(token.span.start);
        separate(state, Head { level, list, start }, token)
    } else {
        let head = Head {
            level,
            list,
            start: None,
        };
        request(head, inner.pos, member(level), Phase::First)
    }
}

fn wrap(state: &mut Parser, level: Level, list: list::Head, span: Span) -> Step {
    let kind = match level {
        Level::Intersection => Kind::IntersectionType(list.items),
        Level::Union => Kind::UnionType(list.items),
    };
    publish(
        state,
        Node {
            span,
            context: list.context,
            kind,
        },
    )
}

fn finish(state: &mut Parser, head: Head, item: cursor::Read) -> Step {
    let Some(start) = head.start else {
        return cursor::done(item);
    };
    let stop = item.stop;
    let list = list::append(head.list, item.node, stop, false);
    wrap(state, head.level, list, Span { start, stop })
}

fn another(state: &mut Parser, head: Head, item: cursor::Read, op: Token) -> Step {
    let start = match head.start {
        Some(pos) => pos,
        None => item.node.span.start,
    };
    let list = list::append(head.list, item.node, item.stop, false);
    separate(
        state,
        Head {
            level: head.level,
            list,
            start: Some(start),
        },
        op,
    )
}

fn advance(src: Input<'_, '_>, state: &mut Parser, head: Head, item: cursor::Read) -> Step {
    let token = match scan(src, item.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if token.kind == separator(head.level) {
        another(state, head, item, token)
    } else {
        finish(state, head, item)
    }
}

fn intersection(level: Level) -> bool {
    matches!(level, Level::Intersection)
}

fn fallback(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    if head.list.context.type_probe {
        let token = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if type_operator::boundary(token.kind, intersection(head.level)) {
            let child = Request {
                pos,
                depth: head.list.depth,
                context: head.list.context,
            };
            return match annotation::missing(state, child) {
                Step::Done(Ok(Value::Node(node))) => advance(
                    src,
                    state,
                    head,
                    cursor::Read {
                        node,
                        stop: node.span.stop,
                    },
                ),
                other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
            };
        }
    }
    let target = member(head.level);
    request(head, pos, target, Phase::Member(pos))
}

fn retry(src: Input<'_, '_>, state: &mut Parser, head: Head, phase: Phase) -> Step {
    match phase {
        Phase::First => failed(ParseError::Miss),
        Phase::Function(pos) => request(
            head,
            pos,
            NodeRule::ConstructorType,
            Phase::Constructor(pos),
        ),
        Phase::Constructor(pos) => fallback(src, state, head, pos),
        Phase::Member(offset) => failed(ParseError::SyntaxError { offset }),
    }
}

fn accept(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    phase: Phase,
    item: cursor::Read,
) -> Step {
    if head.list.context.type_probe {
        return advance(src, state, head, item);
    }
    match phase {
        Phase::Function(offset) | Phase::Constructor(offset) => {
            failed(ParseError::SyntaxError { offset })
        }
        Phase::First | Phase::Member(_) => advance(src, state, head, item),
    }
}

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    phase: Phase,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => accept(src, state, head, phase, item),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => retry(src, state, head, phase),
        Err(StageError::Pending(target)) => pending(state, head.list.saved, target),
        other @ Err(_) => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const UNION: Rule = Rule::Node(NodeRule::UnionType);
    const INTERSECTION: Rule = Rule::Node(NodeRule::IntersectionType);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn singleton_keeps_the_cursor_and_series_end_at_the_last_consumed_byte() {
        for rule in [INTERSECTION, UNION] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b".x", &mut s, request(64, true), rule),
                Ok(Value::At(n, 2)) if n.span.stop == 0
            ));
        }
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = probe_incremental(b"A | .x", &mut s, request(64, true), UNION)
        else {
            panic!("expected a union")
        };
        let Kind::UnionType(ref items) = s.node(n.id).unwrap().kind else {
            panic!("expected a union wrapper")
        };
        assert_eq!((n.span.stop, items.span.stop), (6, 6));
    }

    fn singleton(mode: Mode, text: &str, rule: Rule, depth: usize) {
        let src = text.as_bytes();
        let mut s = Parser::empty(mode);
        assert!(matches!(
            probe_incremental(src, &mut s, request(depth - 1, false), rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(depth, false), rule) else {
            panic!("expected a type in {text}")
        };
        let node = s.node(n.id).unwrap();
        assert_eq!(n.span.stop, text.len());
        if text == "  number" {
            assert!(matches!(node.kind, Kind::KeywordType(TokenKind::KwNumber)));
            assert_eq!((n.span.start, s.log.checkpoint()), (2, 1));
        } else {
            let (Kind::UnionType(types) | Kind::IntersectionType(types)) = &node.kind else {
                panic!("missing wrapper")
            };
            assert_eq!(
                matches!(node.kind, Kind::UnionType(_)),
                matches!(rule, Rule::Node(NodeRule::UnionType))
            );
            assert!(!node.context.allow_conditional_type);
            assert_eq!((n.span.start, s.log.checkpoint()), (1, 2));
            assert_eq!((types.span.start, types.span.stop), (0, text.len()));
            assert_eq!(types.values.len(), 1);
            assert!(!types.trailing_comma);
        }
    }

    #[test]
    fn only_a_bare_singleton_returns_the_original_item() {
        for mode in [Mode::Ts, Mode::Tsx] {
            singleton(mode, "  number", INTERSECTION, 5);
            singleton(mode, "  number", UNION, 6);
            singleton(mode, " | number", UNION, 6);
            singleton(mode, " & number", INTERSECTION, 5);
        }
    }

    #[test]
    fn groups_by_precedence_and_keeps_each_list_flat() {
        let src = b"  number | string & boolean & void | false";
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(6, false), UNION) else {
            panic!("expected a union")
        };
        let Kind::UnionType(ref xs) = s.node(n.id).unwrap().kind else {
            panic!("expected union children")
        };
        assert_eq!(
            (n.span.start, n.span.stop, xs.span.start),
            (2, src.len(), 0)
        );
        assert_eq!((xs.values.len(), s.log.checkpoint()), (3, 9));
        let mid = s.node(xs.values[1]).unwrap();
        let Kind::IntersectionType(ref ys) = mid.kind else {
            panic!("expected intersection children")
        };
        assert_eq!(ys.values.len(), 3);
        assert_eq!(
            &src[ys.span.start..ys.span.stop],
            b" string & boolean & void"
        );
        assert_eq!(mid.span.start, ys.span.start + 1);
    }

    #[test]
    fn separators_progress_past_probe_holes_before_trivia() {
        for (src, rule) in [("| | /*x*/ >>=", UNION), ("& & /*x*/ |", INTERSECTION)] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut s, request(4, true), rule)
            else {
                panic!("expected a series")
            };
            let (Kind::IntersectionType(xs) | Kind::UnionType(xs)) = &s.node(n.id).unwrap().kind
            else {
                panic!("expected a wrapped type")
            };
            assert_eq!((n.span.stop, xs.span.stop, s.log.checkpoint()), (3, 3, 2));
            assert_eq!(xs.values.len(), 2);
            for (&id, at) in xs.values.iter().zip([1, 3]) {
                let hole = s.node(id).unwrap();
                assert!(matches!(hole.kind, Kind::MissingTypeReference));
                assert_eq!((hole.span.start, hole.span.stop), (at, at));
            }
        }
    }

    #[test]
    fn pending_rewinds_both_levels_to_the_existing_prefix() {
        for text in [
            "p number | string & {[K in T]: U; get x(){class C{}}}",
            "p number | (() => {[K in T]: U; get x(){class C{}}})",
            "p & (new () => {[K in T]: U; get x(){class C{}}})",
        ] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut s, request(1, false), name).is_ok());
            let mut q = request(64, false);
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut s, q, UNION),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            assert!(s.log.token(1).is_none());
        }
    }

    #[test]
    fn ungrouped_callable_members_fail_at_the_separator_end() {
        for (src, end) in [
            ("p number | () => {[K in T]: U; get x(){class C{}}}", 10),
            ("p & new () => {[K in T]: U; get x(){class C{}}}", 3),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(64, false);
            q.pos = 1;
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, q, UNION),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == end
            ));
        }
    }

    fn callable_after_separator(constructor: bool) {
        let mut s = Parser::empty(Mode::Ts);
        let src = b" |   number";
        let Step::Call(Rule::Node(NodeRule::FunctionType), child, mut frame) =
            enter(src, &mut s, request(8, false), UNION)
        else {
            panic!("expected function type")
        };
        assert_eq!((child.pos, child.depth), (2, 7));
        if constructor {
            let miss = Err(StageError::Parse(ParseError::Miss));
            let Step::Call(Rule::Node(NodeRule::ConstructorType), next, retry) =
                resume(src, &mut s, frame, miss)
            else {
                panic!("expected constructor type")
            };
            assert_eq!((next.pos, next.depth), (2, 7));
            frame = retry;
        }
        let answer = probe_incremental(src, &mut s, child, Rule::Node(NodeRule::KeywordType));
        assert!(matches!(
            resume(src, &mut s, frame, answer),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 2
            })))
        ));
    }

    #[test]
    fn callable_choice_precedes_the_member_and_uses_the_separator_end() {
        callable_after_separator(false);
        callable_after_separator(true);
        for text in ["| () => ,", "| new () => ,"] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(20, true), UNION)
            else {
                panic!("expected a callable in a type probe")
            };
            assert_eq!(n.span.stop, text.len() - 2);
            let Kind::UnionType(ref xs) = s.node(n.id).unwrap().kind else {
                panic!("expected a union")
            };
            assert!(matches!(
                s.node(xs.values[0]).unwrap().kind,
                Kind::FunctionType { .. } | Kind::ConstructorType { .. }
            ));
        }
    }

    #[test]
    fn an_opening_scan_precedes_child_depth_but_a_separator_consumes_it() {
        for rule in [INTERSECTION, UNION] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"/*", &mut s, request(1, false), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 2 }
                )))
            ));
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"| /*", &mut s, request(1, false), UNION),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }
}
