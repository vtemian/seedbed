use alloc::vec::Vec;

use super::action::{finish, seq_extend, singleton_seq};
use super::expression::parse_star_expressions;
use super::{
    Memoized, Parser, Separated, Sequence, Step, at, at_soft_keyword, descend, first_item, matched,
    memoized, no_match, not_yet, optional, repeat_separated,
};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{NodeId, NodeKind};

#[derive(Clone, Copy)]
enum KeywordStatement {
    Return,
    Import,
    Raise,
    Pass,
    Del,
    Yield,
    Assert,
    Break,
    Continue,
    Global,
    Nonlocal,
}

pub(super) fn parse_file(source: &[u8], state: Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let budget = descend(&state, pos, budget)?;
    let (state, found) = parse_statements(source, state, pos, budget)?;
    let (body, after) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos),
    };
    if !at(&state, after, TokenKind::EndOfFile) {
        return no_match(state);
    }
    finish(state, NodeKind::Module { body }, pos, after + 1)
}

pub(super) fn parse_statements(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(&state, pos, budget)?;
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let (state, sequence) = repeat_statement(source, state, budget, empty)?;
    if sequence.end == pos {
        return no_match(state);
    }
    matched(state, sequence.items, sequence.end)
}

fn repeat_statement(
    source: &[u8],
    state: Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<(Parser, Sequence), ParseError> {
    let mut state = state;
    let mut sequence = sequence;
    loop {
        let (next, found) = parse_statement(source, state, sequence.end, budget)?;
        state = next;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items = seq_extend(sequence.items, &hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok((state, sequence)),
        }
    }
}

pub(super) fn parse_statement(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(&state, pos, budget)?;
    let (state, found) = parse_compound_stmt(source, state, pos, budget)?;
    if let Some(hit) = found {
        return matched(state, singleton_seq(hit.value), hit.end);
    }
    parse_simple_stmts(source, state, pos, budget)
}

pub(super) fn parse_simple_stmts(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(&state, pos, budget)?;
    let (state, found) = simple_stmts_single(source, state, pos, budget)?;
    if let Some(hit) = found {
        return matched(state, hit.value, hit.end);
    }
    simple_stmts_gathered(source, state, pos, budget)
}

fn simple_stmts_single(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let (state, found) = parse_simple_stmt(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match(state);
    };
    if at(&state, first.end, TokenKind::Semi) || !at(&state, first.end, TokenKind::Newline) {
        return no_match(state);
    }
    matched(state, singleton_seq(first.value), first.end + 1)
}

fn simple_stmts_gathered(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let (state, found) = parse_simple_stmt(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match(state);
    };
    let (state, sequence) = repeat_separated(
        source,
        state,
        budget,
        Separated::SemiSimpleStmt,
        first_item(first.value, first.end),
    )?;
    let end = optional(&state, sequence.end, TokenKind::Semi);
    if !at(&state, end, TokenKind::Newline) {
        return no_match(state);
    }
    matched(state, sequence.items, end + 1)
}

pub(super) fn parse_simple_stmt(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(&state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::SimpleStmt)
}

pub(super) fn simple_stmt_raw(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let (state, found) = parse_assignment(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = type_alias_statement(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = expression_statement(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    keyword_statements(source, state, pos, budget)
}

fn keyword_statements(source: &[u8], state: Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Return)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Import)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Raise)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Pass)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Del)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Yield)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Assert)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Break)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Continue)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    let (state, found) = keyword_statement(source, state, pos, budget, KeywordStatement::Global)?;
    if let Some(hit) = found {
        return Ok((state, Some(hit)));
    }
    keyword_statement(source, state, pos, budget, KeywordStatement::Nonlocal)
}

fn type_alias_statement(source: &[u8], state: Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at_soft_keyword(source, &state, pos, b"type") {
        return no_match(state);
    }
    parse_type_alias(source, state, pos, budget)
}

fn expression_statement(source: &[u8], state: Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let (state, found) = parse_star_expressions(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match(state);
    };
    finish(state, NodeKind::Expr { value: value.value }, pos, value.end)
}

fn starts_keyword_statement(state: &Parser, pos: usize, which: KeywordStatement) -> bool {
    match which {
        KeywordStatement::Return => at(state, pos, TokenKind::KwReturn),
        KeywordStatement::Import => {
            at(state, pos, TokenKind::KwImport) || at(state, pos, TokenKind::KwFrom)
        }
        KeywordStatement::Raise => at(state, pos, TokenKind::KwRaise),
        KeywordStatement::Pass => at(state, pos, TokenKind::KwPass),
        KeywordStatement::Del => at(state, pos, TokenKind::KwDel),
        KeywordStatement::Yield => at(state, pos, TokenKind::KwYield),
        KeywordStatement::Assert => at(state, pos, TokenKind::KwAssert),
        KeywordStatement::Break => at(state, pos, TokenKind::KwBreak),
        KeywordStatement::Continue => at(state, pos, TokenKind::KwContinue),
        KeywordStatement::Global => at(state, pos, TokenKind::KwGlobal),
        KeywordStatement::Nonlocal => at(state, pos, TokenKind::KwNonlocal),
    }
}

fn keyword_statement(
    source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
    which: KeywordStatement,
) -> Step<NodeId> {
    if !starts_keyword_statement(&state, pos, which) {
        return no_match(state);
    }
    match which {
        KeywordStatement::Return => parse_return_stmt(source, state, pos, budget),
        KeywordStatement::Import => parse_import_stmt(source, state, pos, budget),
        KeywordStatement::Raise => parse_raise_stmt(source, state, pos, budget),
        KeywordStatement::Pass => parse_pass_stmt(source, state, pos, budget),
        KeywordStatement::Del => parse_del_stmt(source, state, pos, budget),
        KeywordStatement::Yield => parse_yield_stmt(source, state, pos, budget),
        KeywordStatement::Assert => parse_assert_stmt(source, state, pos, budget),
        KeywordStatement::Break => parse_break_stmt(source, state, pos, budget),
        KeywordStatement::Continue => parse_continue_stmt(source, state, pos, budget),
        KeywordStatement::Global => parse_global_stmt(source, state, pos, budget),
        KeywordStatement::Nonlocal => parse_nonlocal_stmt(source, state, pos, budget),
    }
}

pub(super) fn parse_pass_stmt(
    _source: &[u8],
    state: Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(&state, pos, budget)?;
    if !at(&state, pos, TokenKind::KwPass) {
        return no_match(state);
    }
    finish(state, NodeKind::Pass, pos, pos + 1)
}

pub(super) fn parse_compound_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_assignment(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_type_alias(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_return_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_import_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_raise_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_del_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_yield_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_assert_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_break_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_continue_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_global_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}

pub(super) fn parse_nonlocal_stmt(
    _source: &[u8],
    state: Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet(state)
}
