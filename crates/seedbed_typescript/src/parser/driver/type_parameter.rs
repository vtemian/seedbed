use super::type_parameter_name::{Lead, read};
use super::{Frame, Reply, Step, failed, missing_expression, pending, power, publish, type_ahead};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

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

fn typed(state: &mut Parser, saved: usize, depth: usize) -> Step {
    if depth == 0 {
        return failed(ParseError::Exhausted);
    }
    pending(state, saved, Rule::Node(NodeRule::Type))
}

fn complete(
    state: &mut Parser,
    head: Head,
    expression: Option<NodeId>,
    stop: usize,
    next: TokenKind,
) -> Step {
    if next == TokenKind::Equal {
        return typed(state, head.saved, head.q.depth);
    }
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
                constraint: None,
                default_type: None,
                expression,
            },
        },
    )
}

fn constraint(src: &[u8], state: &mut Parser, head: Head, keyword: Token) -> Step {
    if invalid_escape(head.q.context, keyword.flags) {
        return failed(ParseError::SyntaxError {
            offset: keyword.span.start,
        });
    }
    let pos = keyword.span.stop;
    let first = match type_ahead::constraint_route(src, state.mode, head.q.context, pos) {
        Ok(Some(t)) => t,
        Ok(None) => return typed(state, head.saved, head.q.depth),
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
        Frame::TypeBound(operand),
    )
}

fn bound(src: &[u8], state: &mut Parser, head: Head) -> Step {
    let stop = head.lead.stop;
    let t = match scan(src, stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind == TokenKind::KwExtends {
        constraint(src, state, head, t)
    } else {
        complete(state, head, None, stop, t.kind)
    }
}

pub(super) fn start(src: &[u8], state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match read(src, state, q) {
        Ok(lead) => bound(src, state, Head { saved, q, lead }),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(src: &[u8], state: &mut Parser, input: Operand, reply: Reply) -> Step {
    let value = match reply {
        Ok(Value::Node(n)) => n,
        Err(StageError::Pending(target)) => return pending(state, input.head.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => {
            return missing_expression(src, state, input.pos);
        }
        other => return Step::Done(other),
    };
    let next = match scan(src, value.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Power && !power::allows(state.mode, input.kind) {
        return failed(ParseError::SyntaxError {
            offset: input.start,
        });
    }
    complete(
        state,
        input.head,
        Some(value.id),
        value.span.stop,
        next.kind,
    )
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{AccessRule, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const PARAM: Rule = Rule::Node(NodeRule::TypeParameter);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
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

    #[test]
    fn pending_constraints_and_defaults_restore_the_previous_prefix() {
        for text in [
            "p const T = X",
            "p in T extends F<U>",
            "p T extends -1",
            "p out T extends +x = Y",
            "p T extends +x?.y",
        ] {
            for mode in [Mode::Ts, Mode::Tsx] {
                let src = text.as_bytes();
                let mut s = Parser::empty(mode);
                let name = Rule::Node(NodeRule::IdentifierReference);
                assert!(probe_incremental(src, &mut s, request(1), name).is_ok());
                let mut q = request(16);
                q.pos = 1;
                let Err(StageError::Pending(target)) = probe_incremental(src, &mut s, q, PARAM)
                else {
                    panic!("expected a pending child in {text}")
                };
                if text.ends_with("?.y") {
                    assert!(matches!(target, Rule::Access(AccessRule::OptionalSuffix)));
                } else {
                    assert!(matches!(target, Rule::Node(NodeRule::Type)));
                }
                assert_eq!(s.log.checkpoint(), 1);
                assert_eq!(s.log.token(0).unwrap().span.stop, 1);
                assert!(s.log.token(1).is_none());
            }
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
