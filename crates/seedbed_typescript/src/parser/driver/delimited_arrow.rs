use super::arrow_probe::{Decision, decide};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::Request;
use crate::parser::rule::{DelimitedRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::scanner::scan;
use crate::token::{Goal, Mode};

fn head(src: &[u8], mode: Mode, request: Request, is_async: bool, generic: bool) -> StageError {
    if request.depth == 0 {
        return StageError::Parse(ParseError::Exhausted);
    }
    if is_async {
        let kw = match scan(src, request.pos, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return StageError::Parse(ParseError::Lexical(e)),
        };
        if invalid_escape(request.context, kw.flags) {
            return StageError::Parse(ParseError::SyntaxError {
                offset: kw.span.start,
            });
        }
    }
    let target = if generic {
        DelimitedRule::GenericArrowHead
    } else {
        DelimitedRule::ParenthesizedHead
    };
    StageError::Pending(Rule::Delimited(target))
}

fn speculate(failure: StageError) -> StageError {
    match failure {
        StageError::Parse(ParseError::Lexical(_) | ParseError::SyntaxError { .. }) => {
            StageError::Parse(ParseError::Miss)
        }
        StageError::Parse(_) | StageError::Pending(_) => failure,
    }
}

pub(super) fn issue(
    src: &[u8],
    mode: Mode,
    request: Request,
    is_async: bool,
    generic: bool,
) -> StageError {
    match decide(src, mode, request, is_async, generic) {
        Err(e) => StageError::Parse(e),
        Ok(Decision::Declined) => StageError::Parse(ParseError::Miss),
        Ok(Decision::Possible) => speculate(head(src, mode, request, is_async, generic)),
        Ok(Decision::Definite) => head(src, mode, request, is_async, generic),
    }
}

#[cfg(test)]
mod tests {
    use super::{DelimitedRule, Mode, ParseError, Request, Rule, StageError, issue};
    use crate::parser::full::Context;

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn lexical_and_declined_decisions_precede_the_child_depth_check() {
        fn read(s: &str) -> StageError {
            issue(s.as_bytes(), Mode::Ts, request(0), false, true)
        }
        assert!(matches!(
            read("<T>"),
            StageError::Parse(ParseError::Exhausted)
        ));
        assert!(matches!(
            read("< /*"),
            StageError::Parse(ParseError::Lexical(_))
        ));
        assert!(matches!(read("<!x"), StageError::Parse(ParseError::Miss)));
    }

    #[test]
    fn async_escape_validation_depends_on_commitment_and_type_probe() {
        fn read(s: &str, q: Request, mode: Mode) -> StageError {
            issue(s.as_bytes(), mode, q, true, true)
        }
        let definite = r"  \u0061sync <T,>";
        let possible = r"a\u{73}ync <T>";
        assert!(matches!(
            read(definite, request(0), Mode::Tsx),
            StageError::Parse(ParseError::Exhausted)
        ));
        assert!(matches!(
            read(definite, request(1), Mode::Tsx),
            StageError::Parse(ParseError::SyntaxError { offset: 2 })
        ));
        assert!(matches!(
            read(possible, request(1), Mode::Ts),
            StageError::Parse(ParseError::Miss)
        ));
        let mut q = request(1);
        q.context.type_probe = true;
        for (src, mode) in [(definite, Mode::Tsx), (possible, Mode::Ts)] {
            assert!(matches!(
                read(src, q, mode),
                StageError::Pending(Rule::Delimited(DelimitedRule::GenericArrowHead))
            ));
        }
    }

    #[test]
    fn generic_heads_pend_only_after_a_positive_probe() {
        fn read(s: &str, mode: Mode) -> StageError {
            issue(s.as_bytes(), mode, request(1), true, true)
        }
        assert!(matches!(
            read("async <T>", Mode::Ts),
            StageError::Pending(Rule::Delimited(DelimitedRule::GenericArrowHead))
        ));
        assert!(matches!(
            read("async <T>", Mode::Tsx),
            StageError::Parse(ParseError::Miss)
        ));
        assert!(matches!(
            read("async <T,>", Mode::Tsx),
            StageError::Pending(Rule::Delimited(DelimitedRule::GenericArrowHead))
        ));
    }
}
