use crate::error::{ParseError, cut};
use crate::parser::expression::parse_expression;
use crate::parser::types::optional_annotation;
use crate::parser::{Delimited, Parsed, Parser};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use crate::tree::NodeKind;

pub fn parse_variable_statement(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    let kw = state.take(src, pos, Goal::Normal, TokenKind::KwConst)?;
    let name = cut(state.ident(src, kw.stop), kw.stop)?;
    let (stop, annotation) = optional_annotation(src, state, name.span.stop, remaining)?;
    let equal = cut(state.take(src, stop, Goal::Normal, TokenKind::Equal), stop)?;
    let value = cut(
        parse_expression(src, state, equal.stop, remaining),
        equal.stop,
    )?;
    let stop = value.span.stop;
    let semi = cut(
        state.take(src, stop, Goal::Normal, TokenKind::Semicolon),
        stop,
    )?;
    let decl = state.node(
        Span {
            start: name.span.start,
            stop,
        },
        NodeKind::VariableDeclaration {
            name: name.id,
            annotation,
            initializer: value.id,
        },
    )?;
    let group = Delimited::single(kw, semi, stop, decl.id, false);
    let list = state.node(
        Span {
            start: kw.start,
            stop,
        },
        NodeKind::VariableDeclarationList {
            keyword: TokenKind::KwConst,
            declarations: group.items,
        },
    )?;
    state.node(
        group.span,
        NodeKind::VariableStatement {
            declaration_list: list.id,
        },
    )
}
