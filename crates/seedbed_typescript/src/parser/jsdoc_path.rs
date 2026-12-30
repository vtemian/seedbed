use crate::error::ParseError;
use crate::parser::full::{Kind, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, Mode, TokenKind};

fn path_boundary(src: Input<'_, '_>, mode: Mode, word_stop: usize, stop: usize) -> bool {
    if word_stop < stop {
        match scan(src, stop, Goal::Normal, mode) {
            Ok(next) => next.leading.is_empty(),
            Err(_) => false,
        }
    } else {
        true
    }
}

pub fn parse_jsdoc_namepath_type(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsdoc_namepath_type(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

pub(super) fn read_jsdoc_namepath_type(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let word = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(word) => word,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if word.kind == TokenKind::KwModule {
        if invalid_escape(request.context, word.flags) {
            return Err(ParseError::SyntaxError {
                offset: word.span.start,
            });
        }
        let item = match scan(src, request.pos, Goal::JsdocNamepath, state.mode) {
            Ok(item) => item,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if item.kind == TokenKind::JsdocNamepath {
            if path_boundary(src, state.mode, word.span.stop, item.span.stop) {
                return record(state, request.context, item, Kind::JsDocNamepathType);
            }
            return Err(ParseError::SyntaxError {
                offset: item.span.stop,
            });
        }
    }
    Err(ParseError::Miss)
}

#[cfg(test)]
mod tests {
    use super::parse_jsdoc_namepath_type;
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError};

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 1,
            context: Context::root(),
        }
    }

    #[test]
    fn only_the_namepath_token_is_committed() {
        let mut state = Parser::empty(Mode::Tsx);
        for (src, stop) in [(" /*π*/ module\n* :pkg.T, U", 23), ("module /*π*/ ,", 6)] {
            let at = state.log.checkpoint();
            let Ok(p) = parse_jsdoc_namepath_type(src.as_bytes(), &mut state, request()) else {
                panic!("expected a module namepath")
            };
            assert_eq!(p.span.stop, stop);
            assert!(matches!(
                state.node(p.id).unwrap().kind,
                Kind::JsDocNamepathType
            ));
            assert_eq!(state.log.checkpoint(), at + 1);
            assert!(matches!(
                state.log.token(at).unwrap().goal,
                Goal::JsdocNamepath
            ));
        }
    }

    #[test]
    fn only_extended_paths_require_an_immediate_boundary() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request();
        q.depth = 0;
        assert!(matches!(
            parse_jsdoc_namepath_type(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_jsdoc_namepath_type(b"moduleName/*", &mut state, request()),
            Err(ParseError::Miss)
        ));
        for src in [b"module:pkg ,".as_slice(), b"module:pkg /*"] {
            assert!(matches!(
                parse_jsdoc_namepath_type(src, &mut state, request()),
                Err(ParseError::SyntaxError { offset: 10 })
            ));
        }
        assert!(matches!(
            parse_jsdoc_namepath_type(br"module:x\u{30,", &mut state, request()),
            Err(ParseError::Lexical(LexError::UnterminatedUnicodeEscape {
                offset: 13
            }))
        ));
        let src = br" m\u006fdule:pkg,";
        assert!(matches!(
            parse_jsdoc_namepath_type(src, &mut state, request()),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let mut probe = request();
        probe.context.type_probe = true;
        assert!(parse_jsdoc_namepath_type(src, &mut state, probe).is_ok());
    }

    fn active(src: &[u8]) -> super::Input<'_, '_> {
        super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        }
    }

    #[test]
    fn active_namepath_rescan_keeps_the_goal_and_tests_its_boundary() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request();
            q.pos = 1;
            assert!(matches!(
                super::read_jsdoc_namepath_type(active(b"X\n* module:pkg ,"), &mut state, q),
                Err(ParseError::SyntaxError { offset: 14 })
            ));
            assert_eq!(state.log.checkpoint(), 0);
            let src = b"X\n* module:pkg.T,";
            let Ok(path) = super::read_jsdoc_namepath_type(active(src), &mut state, q) else {
                panic!("expected active jsdoc path")
            };
            assert_eq!((path.span.start, path.span.stop), (4, src.len() - 1));
            assert_eq!(state.log.checkpoint(), 1);
            let token = state.log.token(0).unwrap();
            assert!(matches!(token.goal, Goal::JsdocNamepath));
            assert!(token.preceding_line_break());
        }
    }
}
