use alloc::vec::Vec;

use super::action::{add_list, finish_solid, seq_extend, singleton_seq};
use super::expression::parse_named_expression;
use super::statement::{parse_simple_stmts, parse_statements};
use super::{Parser, Sequence, Step, at, descend, forced, matched, no_match, not_yet};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{NodeId, NodeKind, Stmt};

struct Branch {
    test: NodeId,
    body: Vec<NodeId>,
}

pub(super) fn parse_block(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = block_indented(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_simple_stmts(source, state, pos, budget)
}

fn block_indented(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    if !at(state, pos, TokenKind::Newline) || !at(state, pos + 1, TokenKind::Indent) {
        return no_match();
    }
    let found = parse_statements(source, state, pos + 2, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    if !at(state, body.end, TokenKind::Dedent) {
        return no_match();
    }
    matched(body.value, body.end + 1)
}

pub(super) fn parse_decorators(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let sequence = repeat_decorator(source, state, budget, empty)?;
    if sequence.end == pos {
        return no_match();
    }
    matched(sequence.items, sequence.end)
}

fn repeat_decorator(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = decorator(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items = seq_extend(sequence.items, &singleton_seq(hit.value));
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn decorator(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::At) {
        return no_match();
    }
    let found = parse_named_expression(source, state, pos + 1, budget)?;
    let Some(expression) = found else {
        return no_match();
    };
    if !at(state, expression.end, TokenKind::Newline) {
        return no_match();
    }
    matched(expression.value, expression.end + 1)
}

fn branch(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    keyword: TokenKind,
) -> Step<Branch> {
    if !at(state, pos, keyword) {
        return no_match();
    }
    let found = parse_named_expression(source, state, pos + 1, budget)?;
    let Some(test) = found else {
        return no_match();
    };
    if !at(state, test.end, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_block(source, state, test.end + 1, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    matched(
        Branch {
            test: test.value,
            body: body.value,
        },
        body.end,
    )
}

pub(super) fn parse_if_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if_chain(source, state, pos, budget, TokenKind::KwIf)
}

pub(super) fn parse_elif_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if_chain(source, state, pos, budget, TokenKind::KwElif)
}

fn if_chain(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    keyword: TokenKind,
) -> Step<NodeId> {
    let found = branch(source, state, pos, budget, keyword)?;
    let Some(head) = found else {
        return no_match();
    };
    let found = parse_elif_stmt(source, state, head.end, budget)?;
    if let Some(elif) = found {
        let orelse = singleton_seq(elif.value);
        return finish_if(state, pos, &head.value, &orelse, elif.end);
    }
    let found = parse_else_block(source, state, head.end, budget)?;
    match found {
        Some(hit) => finish_if(state, pos, &head.value, &hit.value, hit.end),
        None => finish_if(state, pos, &head.value, &Vec::new(), head.end),
    }
}

fn finish_if(
    state: &mut Parser,
    pos: usize,
    head: &Branch,
    orelse: &[NodeId],
    end: usize,
) -> Step<NodeId> {
    let body = add_list(state, &head.body)?;
    let orelse = add_list(state, orelse)?;
    let kind = NodeKind::Stmt(Stmt::If {
        test: head.test,
        body,
        orelse,
    });
    finish_solid(state, kind, pos, end)
}

pub(super) fn parse_else_block(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwElse) {
        return no_match();
    }
    let after = forced(state, pos + 1, TokenKind::Colon)?;
    parse_block(source, state, after, budget)
}

pub(super) fn parse_while_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = branch(source, state, pos, budget, TokenKind::KwWhile)?;
    let Some(head) = found else {
        return no_match();
    };
    let found = parse_else_block(source, state, head.end, budget)?;
    match found {
        Some(hit) => finish_while(state, pos, &head.value, &hit.value, hit.end),
        None => finish_while(state, pos, &head.value, &Vec::new(), head.end),
    }
}

fn finish_while(
    state: &mut Parser,
    pos: usize,
    head: &Branch,
    orelse: &[NodeId],
    end: usize,
) -> Step<NodeId> {
    let body = add_list(state, &head.body)?;
    let orelse = add_list(state, orelse)?;
    let kind = NodeKind::Stmt(Stmt::While {
        test: head.test,
        body,
        orelse,
    });
    finish_solid(state, kind, pos, end)
}

pub(super) fn parse_for_stmt(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_with_stmt(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_with_item(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_try_stmt(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_except_block(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_except_star_block(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_finally_block(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
