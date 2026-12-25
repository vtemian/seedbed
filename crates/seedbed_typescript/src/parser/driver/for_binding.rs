use super::{Frame, Next, Reply, StatementFrame, Step, failed, publish, variable_statement};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{DeclarationKind, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, TokenKind};

fn bound_of(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    t.kind == TokenKind::Equal || t.kind == TokenKind::Semicolon || t.kind == TokenKind::Colon
}

fn resource(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if t.kind == TokenKind::KwOf {
        bound_of(src, mode, t.span.stop)
    } else {
        !t.preceding_line_break()
            && (NameRole::Ordinary.accepts(t.kind) || t.kind == TokenKind::LeftBrace)
    }
}

fn lead(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if t.kind == TokenKind::KwVar || t.kind == TokenKind::KwLet || t.kind == TokenKind::KwConst {
        true
    } else if t.kind == TokenKind::KwUsing {
        resource(src, mode, t.span.stop)
    } else if t.kind == TokenKind::KwAwait {
        variable_statement::allowed(src, mode, t.span.stop, DeclarationKind::AwaitUsing)
    } else {
        false
    }
}

pub(super) fn start(src: Input<'_, '_>, mode: Mode, q: Request) -> Step {
    if !lead(src, mode, q.pos) {
        return failed(ParseError::Miss);
    }
    let mut child = q;
    child.context.allow_in = false;
    Step::Call(
        Rule::Node(NodeRule::DeclarationList),
        child,
        Frame::Statements(StatementFrame::ForBinding(q)),
    )
}

pub(super) fn finish(state: &mut Parser, q: Request, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(list)) => publish(
            state,
            Node {
                span: list.span,
                context: q.context,
                kind: Kind::LoopDeclarations(list.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: q.pos })
        }
        other => Step::Done(other),
    }
}

pub(super) fn initial(q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ForBinding),
        q,
        Frame::Retry(q, Next::ForExpression),
    )
}

pub(super) fn expression(mut q: Request) -> Step {
    q.context.allow_in = false;
    Step::Call(Rule::Node(NodeRule::Expression), q, Frame::Forward)
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn for_binding_lookahead_does_not_consume_tokens_or_spend_depth() {
        for src in [
            "using of xs)",
            "using\nname",
            "await x",
            "using of /*",
            "/*",
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let rule = Rule::Node(NodeRule::ForBinding);
            assert!(matches!(
                probe_incremental(
                    src.as_bytes(),
                    &mut s,
                    Request {
                        depth: 1,
                        ..request()
                    },
                    rule
                ),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn for_init_alternatives_preserve_each_others_context() {
        for (src, list) in [
            ("using of xs)", false),
            ("using of=0;;)", true),
            ("let of xs)", true),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let rule = Rule::Node(NodeRule::ForInit);
            let Ok(Value::Node(p)) = probe_incremental(src.as_bytes(), &mut s, request(), rule)
            else {
                panic!("expected header initializer")
            };
            let node = s.node(p.id).unwrap();
            assert_eq!(matches!(node.kind, Kind::LoopDeclarations(_)), list);
            assert_eq!(node.context.allow_in, list);
        }
    }
}
