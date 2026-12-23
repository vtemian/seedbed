use super::{Frame, Next, Reply, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Route {
    NewTarget,
    ClassHead,
    FunctionHead,
    Atom,
}

#[derive(Clone, Copy)]
pub(super) enum Alternative {
    Object(Route),
    Template(Route),
    AfterTemplate(Route),
    New,
    AfterNew(Route),
    Literal,
    This,
    Super,
    Private,
    Name,
}

fn route(kind: TokenKind) -> Route {
    if kind == TokenKind::KwNew {
        Route::NewTarget
    } else if kind == TokenKind::KwClass || kind == TokenKind::At {
        Route::ClassHead
    } else if kind == TokenKind::KwFunction || kind == TokenKind::KwAsync {
        Route::FunctionHead
    } else {
        Route::Atom
    }
}

fn candidate(q: Request, target: NodeRule, next: Alternative) -> Step {
    Step::Call(Rule::Node(target), q, Frame::Retry(q, Next::Primary(next)))
}

fn choices(inner: Request, path: Route) -> Step {
    candidate(inner, NodeRule::ArrayLiteral, Alternative::Object(path))
}

pub(super) fn retry(q: Request, alt: Alternative) -> Step {
    match alt {
        Alternative::Object(path) => {
            candidate(q, NodeRule::ObjectLiteral, Alternative::Template(path))
        }
        Alternative::Template(path) => candidate(
            q,
            NodeRule::TemplateExpression,
            Alternative::AfterTemplate(path),
        ),
        Alternative::AfterTemplate(path) => match path {
            Route::NewTarget => candidate(q, NodeRule::MetaProperty, Alternative::New),
            Route::ClassHead | Route::FunctionHead | Route::Atom => {
                candidate(q, NodeRule::NewExpression, Alternative::AfterNew(path))
            }
        },
        Alternative::New => candidate(q, NodeRule::NewExpression, Alternative::Literal),
        Alternative::AfterNew(path) => match path {
            Route::ClassHead => candidate(q, NodeRule::ClassExpression, Alternative::Literal),
            Route::FunctionHead => candidate(q, NodeRule::FunctionExpression, Alternative::Literal),
            Route::NewTarget | Route::Atom => candidate(q, NodeRule::Literal, Alternative::This),
        },
        Alternative::Literal => candidate(q, NodeRule::Literal, Alternative::This),
        Alternative::This => candidate(q, NodeRule::ThisExpression, Alternative::Super),
        Alternative::Super => candidate(q, NodeRule::SuperKeyword, Alternative::Private),
        Alternative::Private => candidate(q, NodeRule::PrivateName, Alternative::Name),
        Alternative::Name => {
            Step::Call(Rule::Node(NodeRule::IdentifierReference), q, Frame::Forward)
        }
    }
}

pub(super) struct Head {
    saved: usize,
    context: Context,
    left: Span,
}

fn group(state: &mut Parser, inner: Request, left: Token) -> Step {
    let head = Head {
        saved: state.log.checkpoint(),
        context: inner.context,
        left: left.span,
    };
    let child = Request {
        pos: left.span.stop,
        depth: inner.depth,
        context: Context {
            allow_in: true,
            ..inner.context
        },
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(Rule::Node(NodeRule::Expression), child, Frame::Group(head))
}

pub(super) fn start(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind == TokenKind::LeftParen {
        group(state, inner, left)
    } else {
        choices(inner, route(left.kind))
    }
}

fn close(src: &[u8], state: &mut Parser, head: &Head, child: Parsed) -> Step {
    let offset = child.span.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightParen {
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
            kind: Kind::ParenthesizedExpression(child.id),
        },
    )
}

pub(super) fn finish(src: &[u8], state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(child)) => close(src, state, head, child),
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
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Goal, LexError, Mode, NodeRule, ParseError, Rule};
    use core::mem::discriminant;

    const PRIMARY: Rule = Rule::Node(NodeRule::PrimaryExpression);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn normal_lookahead_precedes_child_depth_and_commits_no_tokens() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(0), PRIMARY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1), PRIMARY),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        for text in ["", "+x", "import.meta"] {
            let src = text.as_bytes();
            assert!(matches!(
                probe_incremental(src, &mut state, request(1), PRIMARY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(matches!(
                probe_incremental(src, &mut state, request(2), PRIMARY),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn atom_retries_share_depth_and_keep_the_selected_lexical_goal() {
        for (text, kind, goal) in [
            (" x", Kind::Identifier, Goal::Normal),
            (" #x", Kind::PrivateIdentifier, Goal::Normal),
            (" this", Kind::ThisKeyword, Goal::Normal),
            (" super", Kind::SuperKeyword, Goal::Normal),
            (" true", Kind::TrueKeyword, Goal::Normal),
            (" 2n", Kind::BigIntLiteral, Goal::Normal),
            (" /x+/g", Kind::RegularExpressionLiteral, Goal::Regex),
            (
                " `x`",
                Kind::NoSubstitutionTemplateLiteral,
                Goal::TemplateStart,
            ),
        ] {
            let src = text.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src, &mut state, request(1), PRIMARY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(2), PRIMARY) else {
                panic!("expected an atom")
            };
            let node = state.node(p.id).unwrap();
            assert_eq!(discriminant(&node.kind), discriminant(&kind));
            assert_eq!((node.span.start, node.span.stop), (1, src.len()));
            assert_eq!(state.log.checkpoint(), 1);
            let first = state.log.token(0).unwrap();
            assert_eq!(discriminant(&first.goal), discriminant(&goal));
        }
    }

    #[test]
    fn group_restores_in_for_the_child_and_keeps_the_outer_context() {
        let src = b" (yield,yield )+x";
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        q.context.yield_context = true;
        q.context.allow_in = false;
        q.context.decorator = true;
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, q, PRIMARY) else {
            panic!("expected a group")
        };
        let node = state.node(p.id).unwrap();
        let Kind::ParenthesizedExpression(id) = node.kind else {
            panic!("expected the parenthesized expression")
        };
        assert_eq!((node.span.start, node.span.stop), (1, 15));
        assert!(node.context.decorator && !node.context.allow_in);
        let child = state.node(id).unwrap();
        assert!(matches!(child.kind, Kind::BinaryExpression(..)));
        assert_eq!((child.span.start, child.span.stop), (2, 13));
        assert!(child.context.allow_in && !child.context.decorator);
        assert_eq!(state.log.checkpoint(), 5);
        let mut short = Parser::empty(Mode::Ts);
        q.depth = 3;
        assert!(matches!(
            probe_incremental(src, &mut short, q, PRIMARY),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
