use super::{Frame, Reply, StatementFrame, Step, failed, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::Value;
use crate::parser::full::{DeclarationKind, Kind, Node, Parser, Request};
use crate::parser::jump::read_checked_stop;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

fn keyword(kind: TokenKind) -> Option<DeclarationKind> {
    if kind == TokenKind::KwVar {
        Some(DeclarationKind::Var)
    } else if kind == TokenKind::KwLet {
        Some(DeclarationKind::Let)
    } else if kind == TokenKind::KwConst {
        Some(DeclarationKind::Const)
    } else if kind == TokenKind::KwUsing {
        Some(DeclarationKind::Using)
    } else if kind == TokenKind::KwAwait {
        Some(DeclarationKind::AwaitUsing)
    } else {
        None
    }
}

fn resource(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    !t.preceding_line_break()
        && (NameRole::Ordinary.accepts(t.kind) || t.kind == TokenKind::LeftBrace)
}

pub(super) fn allowed(src: Input<'_, '_>, mode: Mode, pos: usize, kind: DeclarationKind) -> bool {
    match kind {
        DeclarationKind::Var => true,
        DeclarationKind::Let => match scan(src, pos, Goal::Normal, mode) {
            Ok(t) => {
                NameRole::Ordinary.accepts(t.kind)
                    || t.kind == TokenKind::LeftBrace
                    || t.kind == TokenKind::LeftBracket
            }
            Err(_) => false,
        },
        DeclarationKind::Const => match scan(src, pos, Goal::Normal, mode) {
            Ok(t) => t.kind != TokenKind::KwEnum,
            Err(_) => true,
        },
        DeclarationKind::Using => resource(src, mode, pos),
        DeclarationKind::AwaitUsing => match scan(src, pos, Goal::Normal, mode) {
            Ok(t) => t.kind == TokenKind::KwUsing && resource(src, mode, t.span.stop),
            Err(_) => false,
        },
    }
}

pub(super) fn lead(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    match keyword(t.kind) {
        Some(kind) => allowed(src, mode, t.span.stop, kind),
        None => false,
    }
}

pub(super) fn start(src: Input<'_, '_>, mode: Mode, q: Request) -> Step {
    if !lead(src, mode, q.pos) {
        return failed(ParseError::Miss);
    }
    let mut child = q;
    child.context.allow_in = true;
    Step::Call(
        Rule::Node(NodeRule::DeclarationList),
        child,
        Frame::Statements(StatementFrame::VariableStatement(q)),
    )
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, q: Request, reply: Reply) -> Step {
    let group = match reply {
        Ok(Value::Node(group)) => group,
        other => return Step::Done(other),
    };
    let end = Request {
        pos: group.span.stop,
        ..q
    };
    match read_checked_stop(src, state, end) {
        Ok(stop) => publish(
            state,
            Node {
                span: Span {
                    start: group.span.start,
                    stop,
                },
                context: q.context,
                kind: Kind::VariableStatement(group.id),
            },
        ),
        Err(e) => failed(e),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const RULE: Rule = Rule::Node(NodeRule::VariableStatement);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn statement_lookahead_rejects_non_declarations_without_consuming() {
        for src in [
            "let = x",
            "const enum E {}",
            "using [x] = value;",
            "using\nx = value;",
            "await using\nx = value;",
            "await x",
            "let /*",
            "/*",
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(), RULE),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0, "{src}");
        }
    }

    #[test]
    fn statement_restores_in_for_the_list_and_preserves_its_own_scope() {
        let src = b"const x = k in o; next";
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request();
        q.context.allow_in = false;
        let Ok(Value::Node(p)) = probe_incremental(src, &mut s, q, RULE) else {
            panic!("expected a variable statement")
        };
        let node = s.node(p.id).unwrap();
        let Kind::VariableStatement(list) = node.kind else {
            panic!("expected a variable statement")
        };
        assert!(!node.context.allow_in);
        assert!(s.node(list).unwrap().context.allow_in);
        assert_eq!(p.span.stop, 17);
        assert_eq!(s.node(list).unwrap().span.stop, 16);
        assert_eq!(s.log.checkpoint(), 7);
    }

    #[test]
    fn all_leads_select_a_list_and_allow_automatic_termination() {
        for src in [
            "var x",
            "let [x] = a",
            "const {x} = a",
            "using {x} = a",
            "await\nusing x = a",
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let input = alloc::format!("{src}\nnext");
            let Ok(Value::Node(p)) = probe_incremental(input.as_bytes(), &mut s, request(), RULE)
            else {
                panic!("expected a declaration in {src}")
            };
            assert_eq!(p.span.stop, src.len());
        }
    }

    #[test]
    fn required_termination_and_depth_errors_propagate() {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"var x y", &mut s, request(), RULE),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
        ));
        let q = Request {
            depth: 1,
            ..request()
        };
        assert!(matches!(
            probe_incremental(b"var x", &mut s, q, RULE),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
