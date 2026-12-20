use alloc::vec::Vec;

use crate::error::{ParseError, cut};
use crate::parser::keyword::first_keyword_escape;
use crate::parser::statement::parse_statement;
use crate::parser::{Parsed, Parser};
use crate::scanner::scan;
use crate::scanner::utf8::validate_utf8;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::tree::{Items, NodeKind, Tree};

pub const MAX_DEPTH: usize = 64;

pub fn parse(src: &[u8], mode: Mode) -> Result<Tree, ParseError> {
    let mut state = Parser::empty(mode);
    let root = run_file(src, &mut state, MAX_DEPTH)?;
    Ok(Tree {
        root: root.id,
        arena: state.arena,
        log: state.log,
    })
}

fn run_file(src: &[u8], state: &mut Parser, depth: usize) -> Result<Parsed, ParseError> {
    if let Err(e) = validate_utf8(src, 0) {
        return Err(ParseError::Lexical(e));
    }
    let statements = cut(parse_file(src, state, 0, depth), 0)?;
    let eof = end_of_file(src, state, statements.span.stop)?;
    let root = state.node(
        Span {
            start: 0,
            stop: eof.span.stop,
        },
        NodeKind::SourceFile {
            statements,
            end_of_file: eof.id,
        },
    )?;
    if let Some(offset) = first_keyword_escape(src, &state.arena, root.id) {
        return Err(ParseError::SyntaxError { offset });
    }
    Ok(root)
}

fn end_of_file(src: &[u8], state: &mut Parser, pos: usize) -> Result<Parsed, ParseError> {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let span = item.span;
    if item.kind != TokenKind::Eof {
        return Err(ParseError::SyntaxError { offset: span.start });
    }
    state.log.push(item)?;
    state.node(span, NodeKind::EndOfFileToken)
}

pub fn parse_file(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Items, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    let mut values = Vec::new();
    let mut stop = pos;
    loop {
        match parse_statement(src, state, stop, remaining) {
            Ok(statement) => {
                values.push(statement.id);
                stop = statement.span.stop;
            }
            Err(ParseError::Miss) => {
                return Ok(Items {
                    span: Span { start: pos, stop },
                    values,
                    trailing_comma: false,
                });
            }
            Err(e) => return Err(e),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{MAX_DEPTH, parse, run_file};
    use crate::CheckError::{DuplicateJsxAttribute, InvalidSpan, InvalidTree};
    use crate::CheckedError::Parse;
    use crate::ParseError::SyntaxError;
    use crate::{Arena, Mode, Parser, Tree, check, parse_jsx_self_closing_element};
    use crate::{parse_checked, parse_statement};

    fn tsx(src: &[u8]) -> Tree {
        let Ok(tree) = parse(src, Mode::Tsx) else {
            panic!("expected valid TSX");
        };
        tree
    }

    #[test]
    fn escaped_keyword_in_discarded_statement_is_ignored() {
        let src = br"/* i\u0066 (x) y; */ if (x) y;";
        let mut state = Parser::empty(Mode::Ts);
        let saved = state.log.checkpoint();
        assert!(parse_statement(src, &mut state, 3, MAX_DEPTH).is_ok());
        assert!(state.log.checkpoint() > saved);
        state.log.rewind(saved);
        assert!(run_file(src, &mut state, MAX_DEPTH).is_ok());
    }

    #[test]
    fn escaped_number_in_committed_generic_heads_is_rejected() {
        for (text, expected) in [
            (r"f<numbe\u{72}>(x);", 2),
            (r"<T,>(x: \u006eumber) => x;", 8),
        ] {
            let src = text.as_bytes();
            for mode in [Mode::Ts, Mode::Tsx] {
                let raw = parse(src, mode);
                let checked = parse_checked(src, mode);
                assert!(matches!(raw, Err(SyntaxError { offset }) if offset == expected));
                assert!(
                    matches!(checked, Err(Parse(SyntaxError { offset })) if offset == expected)
                );
            }
        }
    }

    #[test]
    fn escaped_keywords_can_be_names() {
        let src = br"const \u006eumber: \u{69}f<T> = numbe\u{72}.\u0063onst;";
        for mode in [Mode::Ts, Mode::Tsx] {
            assert!(parse_checked(src, mode).is_ok());
        }
    }

    #[test]
    fn check_ignores_nodes_discarded_by_rollback() {
        let src = b"/* <A x={1} x={2}/> */ <A x={1}/>;";
        let mut state = Parser::empty(Mode::Tsx);
        let saved = state.log.checkpoint();
        let Ok(candidate) = parse_jsx_self_closing_element(src, &mut state, 3, MAX_DEPTH) else {
            panic!("expected JSX inside comment");
        };
        assert!(state.log.checkpoint() > saved);
        state.log.rewind(saved);
        let Ok(file) = run_file(src, &mut state, MAX_DEPTH) else {
            panic!("expected a file after rollback");
        };
        let mut tree = Tree {
            root: file.id,
            arena: state.arena,
            log: state.log,
        };
        assert!(check(src, &tree).is_ok());
        tree.root = candidate.id;
        assert!(matches!(
            check(src, &tree),
            Err(DuplicateJsxAttribute { offset: 12 })
        ));
    }

    #[test]
    fn first_duplicate_in_source_order_uses_byte_offsets() {
        for (text, expected) in [
            ("<a x={<b y={1} y={2}/>} x={3}/>;", 15),
            ("<a x={1} x={<b y={2} y={3}/>}/>;", 9),
            ("/* 🐱 */ <A data-x={1} data-x={2} />;", 25),
        ] {
            let src = text.as_bytes();
            let Err(DuplicateJsxAttribute { offset }) = check(src, &tsx(src)) else {
                panic!("expected duplicate in {text}");
            };
            assert_eq!(offset, expected, "{text}");
        }
    }

    #[test]
    fn names_are_case_sensitive_and_scoped_to_one_element() {
        let src = b"<A x={1} X={2}/>; <B x={3}/>;";
        assert!(check(src, &tsx(src)).is_ok());
    }

    #[test]
    fn check_rejects_out_of_bounds_names_and_missing_roots() {
        let src = b"<A x={1} x={2}/>;";
        let mut tree = tsx(src);
        assert!(matches!(check(&src[..9], &tree), Err(InvalidSpan)));
        tree.arena = Arena::empty();
        assert!(matches!(check(src, &tree), Err(InvalidTree)));
    }
}
