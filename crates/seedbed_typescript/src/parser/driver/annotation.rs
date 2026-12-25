use super::{Frame, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) fn boundary(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Greater
            | TokenKind::Comma
            | TokenKind::RightParen
            | TokenKind::RightBracket
            | TokenKind::Colon
            | TokenKind::Equal
            | TokenKind::Arrow
    )
}

pub(super) fn missing(state: &mut Parser, child: Request) -> Step {
    let pos = child.pos;
    publish(
        state,
        Node {
            span: Span {
                start: pos,
                stop: pos,
            },
            context: child.context,
            kind: Kind::MissingTypeReference,
        },
    )
}

fn target(src: Input<'_, '_>, state: &mut Parser, child: Request, saved: usize) -> Step {
    if child.context.type_probe {
        let next = match scan(src, child.pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if boundary(next.kind) {
            return missing(state, child);
        }
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        child,
        Frame::Cut(saved, child.pos),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let colon = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if colon.kind != TokenKind::Colon {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let child = Request {
        pos: colon.span.stop,
        ..inner
    };
    if let Err(e) = state.log.push(colon) {
        return failed(e);
    }
    target(src, state, child, saved)
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const ANNOTATION: Rule = Rule::Node(NodeRule::Annotation);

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
    fn probe_holes_are_empty_and_leave_the_boundary_for_the_caller() {
        for text in [
            " :>",
            " : /*t*/ >>=",
            " :,",
            " :)",
            " :]",
            " ::",
            " :=",
            " :=>",
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(ty)) =
                probe_incremental(text.as_bytes(), &mut state, request(1, true), ANNOTATION)
            else {
                panic!("expected a missing type in {text}")
            };
            let node = state.node(ty.id).unwrap();
            assert!(matches!(node.kind, Kind::MissingTypeReference));
            assert!(node.context.type_probe && !node.context.allow_conditional_type);
            assert_eq!((ty.span.start, ty.span.stop), (2, 2));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Colon));
        }
    }

    #[test]
    fn only_a_probe_peeks_before_spending_child_depth() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x", &mut state, request(1, true), ANNOTATION),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1, false), ANNOTATION),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        for q in [request(1, true), request(16, false)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b":/*", &mut state, q, ANNOTATION),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 3 }
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
        for (src, probe) in [(":/*", false), (":)", false), (":T", true)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1, probe), ANNOTATION),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
    }

    #[test]
    fn pending_types_rewind_only_the_annotation() {
        for probe in [false, true] {
            let src = b"x : { [K in T]: U; get x(){class C{}} }";
            let mut state = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(1, false), name).is_ok());
            let mut q = request(64, probe);
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut state, q, ANNOTATION),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert_eq!(state.log.token(0).unwrap().span.stop, 1);
            assert!(state.log.token(1).is_none());
        }
    }

    #[test]
    fn the_colon_cuts_a_type_miss_before_trailing_trivia() {
        let src = b" :   ;";
        let mut state = Parser::empty(Mode::Tsx);
        let Step::Call(Rule::Node(NodeRule::Type), child, frame) =
            enter(src, &mut state, request(5, false), ANNOTATION)
        else {
            panic!("expected the annotation target")
        };
        assert_eq!((child.pos, child.depth), (2, 4));
        assert!(!child.context.allow_conditional_type);
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut state, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 2
            })))
        ));
    }
}
