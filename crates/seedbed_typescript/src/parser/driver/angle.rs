use super::{Frame, Step, failed};
use crate::error::{LexError, ParseError};
use crate::parser::full::Request;
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::token::{Goal, Mode, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Site {
    Type,
    Expression,
}

fn diagnostic(site: Site, problem: LexError) -> Step {
    match site {
        Site::Type => failed(ParseError::Lexical(problem)),
        Site::Expression => failed(ParseError::Miss),
    }
}

fn first(inner: Request, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::TypeArgument),
        Request { pos, ..inner },
        Frame::Forward,
    )
}

fn holes(src: &[u8], mode: Mode, inner: Request, site: Site, mut pos: usize) -> Step {
    loop {
        let t = match scan(src, pos, Goal::Normal, mode) {
            Ok(token) => token,
            Err(e) => return diagnostic(site, e),
        };
        if t.kind != TokenKind::Comma {
            return first(inner, pos);
        }
        pos = t.span.stop;
    }
}

pub(super) fn start(src: &[u8], mode: Mode, inner: Request, site: Site) -> Step {
    let left = match scan(src, inner.pos, Goal::TypeDelimiter, mode) {
        Ok(token) => token,
        Err(e) => return diagnostic(site, e),
    };
    if left.kind != TokenKind::Less {
        return failed(ParseError::Miss);
    }
    if inner.context.type_probe {
        holes(src, mode, inner, site, left.span.stop)
    } else {
        first(inner, left.span.stop)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental};
    use crate::full::{Context, Parser, Request, StageError};
    use crate::{DelimitedRule, LexError, Mode, NodeRule, ParseError, Rule};

    const TYPES: Rule = Rule::Delimited(DelimitedRule::TypeArguments);
    const EXPR: Rule = Rule::Delimited(DelimitedRule::TypeArgumentsInExpression);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn expression_lookahead_discards_lexical_errors_only() {
        for (src, probe) in [("/*", false), ("< /*", true), ("< , , /*", true)] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1, probe), TYPES),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                ))) if offset == src.len()
            ));
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(1, probe), EXPR),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn both_sites_call_the_first_type_before_testing_the_closer() {
        for rule in [TYPES, EXPR] {
            for probe in [true, false] {
                for src in ["", "=", ">", "x", " /*x*/ ("] {
                    let mut state = Parser::empty(Mode::Ts);
                    assert!(matches!(
                        probe_incremental(src.as_bytes(), &mut state, request(1, probe), rule),
                        Err(StageError::Parse(ParseError::Miss))
                    ));
                }
                for src in ["<", "<T>", "<<T", "<>", "< , , T>", "<,>"] {
                    let mut state = Parser::empty(Mode::Ts);
                    assert!(matches!(
                        probe_incremental(src.as_bytes(), &mut state, request(1, probe), rule),
                        Err(StageError::Parse(ParseError::Exhausted))
                    ));
                    assert!(matches!(
                        probe_incremental(src.as_bytes(), &mut state, request(2, probe), rule),
                        Err(StageError::Pending(Rule::Node(NodeRule::TypeArgument)))
                    ));
                    assert_eq!(state.log.checkpoint(), 0);
                }
            }
        }
    }

    #[test]
    fn speculative_comma_holes_preserve_the_first_explicit_argument_trivia() {
        let mut long = b"<".to_vec();
        long.resize(513, b',');
        long.push(b'>');
        for rule in [EXPR, TYPES] {
            for (src, probe, pos) in [
                ("< /*π*/ , ,  T>".as_bytes(), true, 12),
                ("< /*π*/ , ,  T>".as_bytes(), false, 1),
                (b"< /*".as_slice(), false, 1),
                (long.as_slice(), true, 513),
            ] {
                let mut state = Parser::empty(Mode::Tsx);
                let Step::Call(Rule::Node(NodeRule::TypeArgument), child, _) =
                    enter(src, &mut state, request(2, probe), rule)
                else {
                    panic!("expected the first explicit argument")
                };
                assert_eq!((child.pos, child.depth), (pos, 1));
                assert_eq!(child.context.type_probe, probe);
                assert_eq!(state.log.checkpoint(), 0);
            }
        }
    }
}
