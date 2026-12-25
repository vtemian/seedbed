use super::arrow_probe::name;
use super::{Frame, Step};
use crate::parser::full::{Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, TokenKind};

fn ahead(src: Input<'_, '_>, mode: Mode, inner: Request) -> bool {
    let Ok(first) = scan(src, inner.pos, Goal::Normal, mode) else {
        return false;
    };
    if !name(inner.context, first.kind) {
        return false;
    }
    let Ok(next) = scan(src, first.span.stop, Goal::Normal, mode) else {
        return false;
    };
    next.kind == TokenKind::KwIs && !next.preceding_line_break()
}

pub(super) fn start(src: Input<'_, '_>, state: &Parser, inner: Request) -> Step {
    if ahead(src, state.mode, inner) {
        Step::Call(
            Rule::Node(NodeRule::TypePredicate),
            inner,
            Frame::Cut(state.log.checkpoint(), inner.pos),
        )
    } else {
        Step::Call(Rule::Node(NodeRule::Type), inner, Frame::Forward)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Frame, Step, enter_plain as enter, probe_incremental, resume_plain as resume,
    };
    use crate::full::{Context, Parser, Request, StageError};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const RESULT: Rule = Rule::Node(NodeRule::TypeOrPredicate);

    fn check(text: &str, mode: Mode, context: Context, predicate: bool) {
        let src = text.as_bytes();
        let mut state = Parser::empty(mode);
        let mut q = Request {
            pos: 0,
            depth: 8,
            context,
        };
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, q, name).is_ok());
        q.pos = 1;
        let Step::Call(target, child, frame) = enter(src, &mut state, q, RESULT) else {
            panic!("expected a child in {text}")
        };
        assert_eq!((child.pos, child.depth), (1, 7));
        assert_eq!(child.context.yield_context, context.yield_context);
        assert_eq!(child.context.await_context, context.await_context);
        assert_eq!(child.context.type_probe, context.type_probe);
        assert_eq!(state.log.checkpoint(), 1);
        let miss = Err(StageError::Parse(ParseError::Miss));
        if predicate {
            assert!(
                matches!(target, Rule::Node(NodeRule::TypePredicate)),
                "{text}"
            );
            assert!(matches!(frame, Frame::Cut(1, 1)));
            assert!(matches!(
                resume(src, &mut state, frame, miss),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                    offset: 1
                })))
            ));
        } else {
            assert!(matches!(target, Rule::Node(NodeRule::Type)), "{text}");
            assert!(matches!(frame, Frame::Forward));
            assert!(matches!(
                resume(src, &mut state, frame, miss),
                Step::Done(Err(StageError::Parse(ParseError::Miss)))
            ));
        }
    }

    #[test]
    fn only_a_reference_and_same_line_is_commit_to_a_predicate() {
        for text in [
            "p x is T",
            "p π /*a*/ is",
            "p asserts is T",
            r"p x \u0069s T",
        ] {
            check(text, Mode::Tsx, Context::root(), true);
        }
        for text in [
            "p this is T",
            "p #x is T",
            "p x /*\n*/ is T",
            "p x issue",
            "p /*",
            "p x /*",
        ] {
            check(text, Mode::Ts, Context::root(), false);
        }
    }

    #[test]
    fn the_enclosing_scope_controls_contextual_names() {
        for text in ["p yield is T", "p await is T"] {
            let context = Context {
                yield_context: true,
                await_context: true,
                type_probe: true,
                ..Context::root()
            };
            check(text, Mode::Ts, Context::root(), true);
            check(text, Mode::Tsx, context, false);
        }
    }

    #[test]
    fn speculative_lexical_errors_are_left_for_the_selected_child() {
        let q = Request {
            pos: 0,
            depth: 1,
            context: Context::root(),
        };
        for text in ["/*", "x /*", "x is /*"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, q, RESULT),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }
}
