use super::type_parameter_name::{Lead, read};
use super::{
    Frame, Reply, Step, TypeFrame, cursor, failed, missing_expression, pending, power, publish,
    type_ahead,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

pub(super) struct Head {
    saved: usize,
    q: Request,
    lead: Lead,
}

pub(super) struct Operand {
    head: Head,
    pos: usize,
    start: usize,
    kind: TokenKind,
}

pub(super) enum Phase {
    Constraint,
    Default(Option<NodeId>, Option<NodeId>),
}

fn typed(state: &mut Parser, head: Head, phase: Phase, marker: Token) -> Step {
    let pos = marker.span.stop;
    if let Err(e) = state.log.push(marker) {
        return failed(e);
    }
    let child = Request { pos, ..head.q };
    Step::Call(
        Rule::Node(NodeRule::Type),
        child,
        Frame::Types(Box::new(TypeFrame::ParameterType(head, phase, pos))),
    )
}

fn emit(
    state: &mut Parser,
    head: Head,
    bound: (Option<NodeId>, Option<NodeId>),
    default_type: Option<NodeId>,
    stop: usize,
) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: head.lead.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::TypeParameter {
                modifiers: head.lead.modifiers,
                name: head.lead.identifier,
                constraint: bound.0,
                default_type,
                expression: bound.1,
            },
        },
    )
}

fn tail(
    state: &mut Parser,
    head: Head,
    bound: (Option<NodeId>, Option<NodeId>),
    stop: usize,
    next: Token,
) -> Step {
    if next.kind == TokenKind::Equal {
        typed(state, head, Phase::Default(bound.0, bound.1), next)
    } else {
        emit(state, head, bound, None, stop)
    }
}

fn accept(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    phase: &Phase,
    value: cursor::Read,
) -> Step {
    let stop = value.stop;
    match phase {
        Phase::Constraint => match scan(src, stop, Goal::Normal, state.mode) {
            Ok(t) => tail(state, head, (Some(value.node.id), None), stop, t),
            Err(e) => failed(ParseError::Lexical(e)),
        },
        Phase::Default(constraint, expression) => emit(
            state,
            head,
            (*constraint, *expression),
            Some(value.node.id),
            stop,
        ),
    }
}

pub(super) fn finish_type(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    marker: &(Phase, usize),
    reply: Reply,
) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(n) => accept(src, state, head, &marker.0, n),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: marker.1 })
        }
        other => Step::Done(other),
    }
}

fn constraint(src: Input<'_, '_>, state: &mut Parser, head: Head, keyword: Token) -> Step {
    if invalid_escape(head.q.context, keyword.flags) {
        return failed(ParseError::SyntaxError {
            offset: keyword.span.start,
        });
    }
    let pos = keyword.span.stop;
    let first = match type_ahead::constraint_route(src, state.mode, head.q.context, pos) {
        Ok(Some(t)) => t,
        Ok(None) => return typed(state, head, Phase::Constraint, keyword),
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if let Err(e) = state.log.push(keyword) {
        return failed(e);
    }
    let child = Request { pos, ..head.q };
    let operand = Operand {
        head,
        pos,
        start: first.span.start,
        kind: first.kind,
    };
    Step::Call(
        Rule::Node(NodeRule::UnaryExpression),
        child,
        Frame::Types(Box::new(TypeFrame::TypeBound(operand))),
    )
}

fn bound(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let stop = head.lead.stop;
    let t = match scan(src, stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind == TokenKind::KwExtends {
        constraint(src, state, head, t)
    } else {
        tail(state, head, (None, None), stop, t)
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match read(src, state, q) {
        Ok(lead) => bound(src, state, Head { saved, q, lead }),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(src: Input<'_, '_>, s: &mut Parser, op: Operand, reply: Reply) -> Step {
    let n = match reply {
        Ok(Value::Node(n)) => n,
        Err(StageError::Pending(target)) => return pending(s, op.head.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => {
            return missing_expression(src, s, op.pos);
        }
        other => return Step::Done(other),
    };
    let next = match scan(src, n.span.stop, Goal::Normal, s.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Power && !power::allows(s.mode, op.kind) {
        return failed(ParseError::SyntaxError { offset: op.start });
    }
    tail(s, op.head, (None, Some(n.id)), n.span.stop, next)
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const PARAM: Rule = Rule::Node(NodeRule::TypeParameter);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    fn keyword_children(src: &[u8], s: &mut Parser) -> Step {
        let mut q = request(32);
        q.context.yield_context = true;
        q.context.type_probe = true;
        let mut step = enter(src, s, q, PARAM);
        while let Step::Call(Rule::Node(target), child, frame) = step {
            assert_eq!(child.depth, q.depth - 1);
            assert!(child.context.yield_context && child.context.type_probe);
            let rule = if matches!(target, NodeRule::Type) {
                NodeRule::KeywordType
            } else {
                assert!(matches!(target, NodeRule::UnaryExpression));
                target
            };
            let result = probe_incremental(src, s, child, Rule::Node(rule));
            step = resume(src, s, frame, result);
        }
        step
    }

    #[test]
    fn typed_children_record_each_marker_once_and_keep_the_bound_with_the_default() {
        for (text, typed, expr, fallback, count) in [
            ("T extends number", true, false, false, 3),
            ("T = string", false, false, true, 3),
            ("T extends number = string", true, false, true, 5),
            ("T extends +x = string", false, true, true, 6),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Step::Done(Ok(Value::Node(n))) = keyword_children(text.as_bytes(), &mut s) else {
                panic!("expected a type parameter")
            };
            assert_eq!((n.span.start, n.span.stop), (0, text.len()));
            let Kind::TypeParameter {
                constraint,
                default_type,
                expression,
                ..
            } = s.node(n.id).unwrap().kind
            else {
                panic!("expected type parameter fields")
            };
            assert_eq!(constraint.is_some(), typed);
            assert_eq!(expression.is_some(), expr);
            assert_eq!(default_type.is_some(), fallback);
            assert_eq!(s.log.checkpoint(), count);
            if let Some(id) = constraint {
                assert!(matches!(
                    s.node(id).unwrap().kind,
                    Kind::KeywordType(TokenKind::KwNumber)
                ));
            }
            if typed || expr {
                assert!(s.log.token(1).unwrap().kind == TokenKind::KwExtends);
            }
            if let Some(id) = default_type {
                assert!(matches!(
                    s.node(id).unwrap().kind,
                    Kind::KeywordType(TokenKind::KwString)
                ));
                assert!(s.log.token(count - 2).unwrap().kind == TokenKind::Equal);
            }
        }
    }

    #[test]
    fn a_type_miss_is_cut_at_the_marker_and_other_errors_survive() {
        for (text, offset) in [
            ("T extends X", 9),
            ("T = X", 3),
            ("T extends number = X", 18),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                keyword_children(text.as_bytes(), &mut s),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset: at })))
                    if at == offset
            ));
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            keyword_children(b"T = /*", &mut s),
            Step::Done(Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 6 }
            ))))
        ));
        assert!(matches!(
            keyword_children(b"T extends void /*", &mut s),
            Step::Done(Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 17 }
            ))))
        ));
    }

    #[test]
    fn a_pending_default_rewinds_a_completed_constraint_and_keeps_the_prefix() {
        let src = b"p T extends number = X";
        let mut s = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut s, request(1), name).is_ok());
        let mut q = request(16);
        q.pos = 1;
        let Step::Call(Rule::Node(NodeRule::Type), bound, frame) = enter(src, &mut s, q, PARAM)
        else {
            panic!("expected a type constraint")
        };
        let number = probe_incremental(src, &mut s, bound, Rule::Node(NodeRule::KeywordType));
        let Step::Call(Rule::Node(NodeRule::Type), default, frame) =
            resume(src, &mut s, frame, number)
        else {
            panic!("expected a default")
        };
        assert_eq!((bound.pos, default.pos), (11, 20));
        assert_eq!(s.log.checkpoint(), 5);
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::TypePredicate)));
        assert!(matches!(
            resume(src, &mut s, frame, pending),
            Step::Done(Err(StageError::Pending(Rule::Node(
                NodeRule::TypePredicate
            ))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        assert!(s.log.token(1).is_none());
    }

    #[test]
    fn modified_parameter_ends_at_the_unary_operand() {
        let text = "p /*🍐*/ const in out 𐐀 extends /*π*/ +x /*c*/ + y";
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let mut q = request(16);
            q.pos = 1;
            q.context.yield_context = true;
            let Ok(Value::Node(root)) = probe_incremental(text.as_bytes(), &mut s, q, PARAM) else {
                panic!("expected a type parameter")
            };
            let node = s.node(root.id).unwrap();
            let Kind::TypeParameter {
                modifiers: Some(ref mods),
                name,
                constraint: None,
                default_type: None,
                expression: Some(expr),
            } = node.kind
            else {
                panic!("expected an expression constraint")
            };
            let name = s.node(name).unwrap();
            let expr = s.node(expr).unwrap();
            assert_eq!(root.span.start, text.find("const").unwrap());
            assert_eq!(root.span.stop, text.find(" /*c*/").unwrap());
            assert_eq!(&text[name.span.start..name.span.stop], "𐐀");
            assert!(matches!(name.kind, Kind::Identifier));
            assert_eq!(
                &text[mods.span.start..mods.span.stop],
                " /*🍐*/ const in out"
            );
            assert_eq!(mods.values.len(), 3);
            assert!(
                s.node(mods.values[0])
                    .unwrap()
                    .context
                    .permit_const_modifier
            );
            for part in [node, name, expr] {
                assert!(part.context.yield_context && !part.context.permit_const_modifier);
            }
            assert!(matches!(
                expr.kind,
                Kind::PrefixUnaryExpression {
                    operator: TokenKind::Plus,
                    ..
                }
            ));
            assert_eq!(s.log.checkpoint(), 7);
            assert!(s.log.token(4).unwrap().kind == TokenKind::KwExtends);
        }
    }

    #[test]
    fn depth_is_spent_only_on_the_children_visited() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(b">", &mut s, request(2), PARAM),
                Err(StageError::Parse(ParseError::Miss))
            ));
            for (text, depth) in [(">", 1), ("T", 2), ("in out T", 2), ("T extends +x", 3)] {
                assert!(matches!(
                    probe_incremental(text.as_bytes(), &mut s, request(depth), PARAM),
                    Err(StageError::Parse(ParseError::Exhausted))
                ));
            }
            let Ok(Value::Node(p)) = probe_incremental(b" out, T", &mut s, request(3), PARAM)
            else {
                panic!("out before a comma is a name")
            };
            assert_eq!((p.span.start, p.span.stop), (1, 4));
            assert!(matches!(
                s.node(p.id).unwrap().kind,
                Kind::TypeParameter {
                    modifiers: None,
                    expression: None,
                    ..
                }
            ));
        }
    }

    fn check_pending(text: &str, mode: Mode) {
        let src = text.as_bytes();
        let mut s = Parser::empty(mode);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut s, request(1), name).is_ok());
        let mut q = request(64);
        q.pos = 1;
        let Err(StageError::Pending(target)) = suspend_declaration(src, &mut s, q, PARAM) else {
            panic!("expected a pending child in {text}")
        };
        assert!(matches!(target, Rule::Node(NodeRule::ExportedDeclaration)));
        assert_eq!(s.log.checkpoint(), 1);
        assert_eq!(s.log.token(0).unwrap().span.stop, 1);
        assert!(s.log.token(1).is_none());
    }

    #[test]
    fn pending_constraints_and_defaults_restore_the_previous_prefix() {
        for text in [
            "p const T = {[K in X]: T; get x(){class C{}}}",
            "p in T extends {[K in U]: T; get x(){class C{}}}",
            "p T extends -1 = {[K in X]: T; get x(){class C{}}}",
            "p out T extends +x = {[K in Y]: T; get x(){class C{}}}",
            "p T extends +x(z => {class C{}})",
        ] {
            check_pending(text, Mode::Ts);
            check_pending(text, Mode::Tsx);
        }
    }

    #[test]
    fn invalid_constraints_blame_the_rejected_token_or_missing_operand() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let read = |s: &str| {
                probe_incremental(s.as_bytes(), &mut Parser::empty(mode), request(16), PARAM)
            };
            for (src, start) in [
                (r"T ext\u0065nds U", 2),
                ("T extends >", 10),
                ("T extends +", 11),
                ("T extends /*a*/ +x ** y", 16),
            ] {
                assert!(matches!(
                    read(src),
                    Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == start
                ));
            }
            assert!(matches!(
                read("T extends +x /*"),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 15 }
                )))
            ));
        }
    }
}
