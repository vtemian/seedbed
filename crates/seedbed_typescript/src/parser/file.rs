use alloc::vec::Vec;

use crate::error::{ParseError, cut};
use crate::parser::statement::parse_statement;
use crate::parser::{Parsed, Parser};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::tree::{Items, NodeKind, Tree};

const MAX_DEPTH: usize = 64;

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
    let statements = cut(parse_file(src, state, 0, depth), 0)?;
    let eof = end_of_file(src, state, statements.span.stop)?;
    state.node(
        Span {
            start: 0,
            stop: eof.span.stop,
        },
        NodeKind::SourceFile {
            statements,
            end_of_file: eof.id,
        },
    )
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
