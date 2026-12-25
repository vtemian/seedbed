use super::{Frame, Next, Reply, Step, cursor, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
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

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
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

fn close(src: Input<'_, '_>, state: &mut Parser, head: &Head, child: cursor::Read) -> Step {
    let offset = child.stop;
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
            kind: Kind::ParenthesizedExpression(child.node.id),
        },
    )
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(child) => close(src, state, head, child),
            None => Step::Done(Ok(x)),
        },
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
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Goal, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};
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
    fn closing_tokens_follow_the_cursor_when_the_child_ends_earlier() {
        for (src, outer) in [
            ("([x] )", NodeRule::PrimaryExpression),
            ("[[x] ]", NodeRule::ComputedName),
            ("[[x] ]", NodeRule::ElementAccess),
        ] {
            let bytes = src.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let Step::Call(Rule::Node(NodeRule::Expression), q, frame) =
                enter(bytes, &mut state, request(64), Rule::Node(outer))
            else {
                panic!("expected expression")
            };
            let reply =
                probe_incremental(bytes, &mut state, q, Rule::Node(NodeRule::ElementAccess));
            assert!(matches!(reply, Ok(Value::At(p, 4)) if p.span.stop == 3));
            let result = resume(bytes, &mut state, frame, reply);
            let id = match (outer, result) {
                (NodeRule::ElementAccess, Step::Done(Ok(Value::At(p, 6)))) => p.id,
                (rule, Step::Done(Ok(Value::Node(p)))) => {
                    let node = state.node(p.id).unwrap();
                    assert_eq!((node.span.start, node.span.stop), (0, 6));
                    match (rule, &node.kind) {
                        (NodeRule::ComputedName, Kind::ComputedPropertyName(id))
                        | (NodeRule::PrimaryExpression, Kind::ParenthesizedExpression(id)) => *id,
                        _ => panic!("unexpected wrapper"),
                    }
                }
                _ => panic!("expected a closed expression"),
            };
            let inner = state.node(id).unwrap();
            assert_eq!((inner.span.start, inner.span.stop), (2, 3));
            assert_eq!(state.log.checkpoint(), 5);
            assert_eq!(state.log.token(4).unwrap().span.start, 5);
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

    fn check_guarded_choice(text: &str, guard: NodeRule) {
        let src = text.as_bytes();
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(3);
        q.pos = 1;
        q.context.allow_in = false;
        let mut step = enter(src, &mut state, q, PRIMARY);
        let (early, late) = if matches!(guard, NodeRule::MetaProperty) {
            (guard, NodeRule::NewExpression)
        } else {
            (NodeRule::NewExpression, guard)
        };
        for expected in [
            NodeRule::ArrayLiteral,
            NodeRule::ObjectLiteral,
            NodeRule::TemplateExpression,
            early,
            late,
            NodeRule::Literal,
            NodeRule::ThisExpression,
            NodeRule::SuperKeyword,
            NodeRule::PrivateName,
            NodeRule::IdentifierReference,
        ] {
            let Step::Call(Rule::Node(target), child, frame) = step else {
                panic!("expected another alternative")
            };
            assert_eq!(discriminant(&target), discriminant(&expected));
            assert_eq!((child.pos, child.depth), (1, 2));
            assert!(!child.context.allow_in);
            let miss = Err(StageError::Parse(ParseError::Miss));
            step = resume(src, &mut state, frame, miss);
        }
        assert!(matches!(
            step,
            Step::Done(Err(StageError::Parse(ParseError::Miss)))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn guarded_alternatives_preserve_the_original_request_after_misses() {
        for (text, guard) in [
            ("p new", NodeRule::MetaProperty),
            ("p class", NodeRule::ClassExpression),
            ("p @d", NodeRule::ClassExpression),
            ("p function", NodeRule::FunctionExpression),
            ("p async", NodeRule::FunctionExpression),
        ] {
            check_guarded_choice(text, guard);
        }
    }

    #[test]
    fn new_target_wins_before_a_constructor_and_commits_the_dot() {
        for text in ["new.target", "new /*x*/ .target"] {
            let src = text.as_bytes();
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut short, request(3), PRIMARY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(4), PRIMARY) else {
                panic!("expected a meta-property")
            };
            let node = state.node(p.id).unwrap();
            assert!(matches!(
                node.kind,
                Kind::MetaProperty {
                    keyword: TokenKind::KwNew,
                    ..
                }
            ));
            assert_eq!((p.span.start, p.span.stop), (0, src.len()));
            assert_eq!(state.log.checkpoint(), 3);
            assert!(matches!(state.log.token(1).unwrap().kind, TokenKind::Dot));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"new. ;", &mut state, request(4), PRIMARY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 5 }))
        ));
    }

    #[test]
    fn primary_dispatch_finishes_expression_children_and_empty_lists() {
        for (text, tokens) in [
            ("(x)", 3),
            ("(yield, x)", 5),
            ("[]", 2),
            ("`a${x}`", 3),
            ("new C()", 4),
            ("class C {}", 4),
            ("@d class C {}", 6),
            ("new class {}", 4),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(32);
            q.context.yield_context = true;
            let Ok(Value::Node(p)) = probe_incremental(text.as_bytes(), &mut state, q, PRIMARY)
            else {
                panic!("expected a complete primary expression")
            };
            assert_eq!((p.span.start, p.span.stop), (0, text.len()));
            assert_eq!(state.log.checkpoint(), tokens);
        }
    }

    #[test]
    fn pending_candidates_stop_the_chain_and_restore_the_prefix() {
        for (text, expected) in [
            ("p (x=>{class C{}})", NodeRule::ExportedDeclaration),
            ("p (yield, x=>{class C{}})", NodeRule::ExportedDeclaration),
            ("p `a${x=>{class C{}}}`", NodeRule::ExportedDeclaration),
            ("p new C(x=>{class C{}})", NodeRule::ExportedDeclaration),
            ("p function(){class C{}}", NodeRule::ExportedDeclaration),
            (
                "p async function*(){class C{}}",
                NodeRule::ExportedDeclaration,
            ),
        ] {
            let src = text.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let mut q = request(64);
            q.pos = 1;
            q.context.yield_context = true;
            let Err(StageError::Pending(Rule::Node(target))) =
                suspend_declaration(src, &mut state, q, PRIMARY)
            else {
                panic!("expected a pending primary child")
            };
            assert_eq!(discriminant(&target), discriminant(&expected));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"{}", &mut state, request(16), PRIMARY),
            Ok(Value::Node(_))
        ));
        assert_eq!(state.log.checkpoint(), 2);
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

    #[test]
    fn group_cuts_misses_at_the_last_committed_boundary() {
        let src = b" (  )";
        let mut state = Parser::empty(Mode::Ts);
        let Step::Call(Rule::Node(NodeRule::Expression), child, frame) =
            enter(src, &mut state, request(4), PRIMARY)
        else {
            panic!("expected a grouped child")
        };
        assert_eq!((child.pos, child.depth), (2, 3));
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut state, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 2
            })))
        ));
        let mut q = request(4);
        q.context.yield_context = true;
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"(yield  ]", &mut state, q, PRIMARY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"(yield /*", &mut state, q, PRIMARY),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 9 }
            )))
        ));
    }
}
