use alloc::vec::Vec;

use super::action::{
    add_list, finish, node_range, seq_extend, singleton_range, singleton_seq, store_name,
};
use super::compound::{
    parse_for_stmt, parse_if_stmt, parse_try_stmt, parse_while_stmt, parse_with_stmt,
};
use super::definition::{parse_class_def, parse_function_def};
use super::expression::{parse_expression, parse_star_expressions, parse_yield_expr};
use super::import::{parse_import_from, parse_import_name};
use super::pattern::parse_match_stmt;
use super::target::{
    parse_del_targets, parse_single_subscript_attribute_target, parse_single_target,
    parse_star_targets,
};
use super::type_param::parse_type_params;
use super::{
    Memoized, Parser, Separated, Sequence, Step, at, at_soft_keyword, descend, first_item, matched,
    memoized, no_match, optional, repeat_separated,
};
use crate::error::ParseError;
use crate::text::TextRange;
use crate::token::TokenKind;
use crate::tree::{IdentifierList, Mod, NodeId, NodeKind, Operator, Stmt};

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

pub(super) fn parse_file(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_statements(source, state, pos, budget)?;
    let (body, after) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos),
    };
    if !at(state, after, TokenKind::EndOfFile) {
        return no_match();
    }
    let body = add_list(state, &body)?;
    let type_ignores = add_list(state, &Vec::new())?;
    finish(
        state,
        NodeKind::Mod(Mod::Module { body, type_ignores }),
        pos,
        after + 1,
    )
}

pub(super) fn parse_statements(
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
    let sequence = repeat_statement(source, state, budget, empty)?;
    if sequence.end == pos {
        return no_match();
    }
    matched(sequence.items, sequence.end)
}

enum Statements {
    One(NodeId),
    Many(Vec<NodeId>),
}

fn statement_list(found: Step<Statements>) -> Step<Vec<NodeId>> {
    let Some(hit) = found? else {
        return no_match();
    };
    let nodes = match hit.value {
        Statements::One(node) => singleton_seq(node),
        Statements::Many(nodes) => nodes,
    };
    matched(nodes, hit.end)
}

fn ends_statements(state: &Parser, pos: usize, budget: usize) -> bool {
    budget > 64 && (at(state, pos, TokenKind::Dedent) || at(state, pos, TokenKind::EndOfFile))
}

fn repeat_statement(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        if ends_statements(state, sequence.end, budget) {
            return Ok(sequence);
        }
        let found = statement_batch(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                match hit.value {
                    Statements::One(node) => sequence.items.push(node),
                    Statements::Many(nodes) => {
                        sequence.items = seq_extend(sequence.items, &nodes);
                    }
                }
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_statement(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    statement_list(statement_batch(source, state, pos, budget))
}

fn statement_batch(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Statements> {
    let budget = descend(state, pos, budget)?;
    let found = parse_compound_stmt(source, state, pos, budget)?;
    if let Some(hit) = found {
        return matched(Statements::One(hit.value), hit.end);
    }
    simple_batch(source, state, pos, budget)
}

pub(super) fn parse_simple_stmts(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    statement_list(simple_batch(source, state, pos, budget))
}

fn simple_batch(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<Statements> {
    let budget = descend(state, pos, budget)?;
    let found = simple_stmts_single(source, state, pos, budget)?;
    if let Some(hit) = found {
        return matched(Statements::One(hit.value), hit.end);
    }
    let found = simple_stmts_gathered(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    matched(Statements::Many(hit.value), hit.end)
}

fn simple_stmts_single(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_simple_stmt(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if at(state, first.end, TokenKind::Semi) || !at(state, first.end, TokenKind::Newline) {
        return no_match();
    }
    matched(first.value, first.end + 1)
}

fn simple_stmts_gathered(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let found = parse_simple_stmt(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::SemiSimpleStmt,
        first_item(first.value, first.end),
    )?;
    let end = optional(state, sequence.end, TokenKind::Semi);
    if !at(state, end, TokenKind::Newline) {
        return no_match();
    }
    matched(sequence.items, end + 1)
}

pub(super) fn parse_simple_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::SimpleStmt)
}

pub(super) fn simple_stmt_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if super::cannot_start_expression(state, pos, budget) {
        return keyword_statements(source, state, pos, budget);
    }
    let found = parse_assignment(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = type_alias_statement(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = expression_statement(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    keyword_statements(source, state, pos, budget)
}

fn keyword_statements(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Return)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Import)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Raise)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Pass)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Del)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Yield)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Assert)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Break)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Continue)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Global)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    keyword_statement(source, state, pos, budget, KeywordStatement::Nonlocal)
}

fn type_alias_statement(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at_soft_keyword(source, state, pos, b"type") {
        return no_match();
    }
    parse_type_alias(source, state, pos, budget)
}

fn expression_statement(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_star_expressions(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    finish(
        state,
        NodeKind::Stmt(Stmt::Expr { value: value.value }),
        pos,
        value.end,
    )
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
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: KeywordStatement,
) -> Step<NodeId> {
    if !starts_keyword_statement(state, pos, which) {
        return no_match();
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
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwPass) {
        return no_match();
    }
    finish(state, NodeKind::Stmt(Stmt::Pass), pos, pos + 1)
}

pub(super) fn parse_compound_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = compound_function_def(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = compound_if(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = compound_class_def(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = compound_with(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = compound_for(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = compound_try(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = compound_while(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_match_stmt(source, state, pos, budget)
}

fn compound_function_def(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwDef)
        && !at(state, pos, TokenKind::At)
        && !at(state, pos, TokenKind::KwAsync)
    {
        return no_match();
    }
    parse_function_def(source, state, pos, budget)
}

fn compound_if(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwIf) {
        return no_match();
    }
    parse_if_stmt(source, state, pos, budget)
}

fn compound_class_def(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwClass) && !at(state, pos, TokenKind::At) {
        return no_match();
    }
    parse_class_def(source, state, pos, budget)
}

fn compound_with(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwWith) && !at(state, pos, TokenKind::KwAsync) {
        return no_match();
    }
    parse_with_stmt(source, state, pos, budget)
}

fn compound_for(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwFor) && !at(state, pos, TokenKind::KwAsync) {
        return no_match();
    }
    parse_for_stmt(source, state, pos, budget)
}

fn compound_try(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwTry) {
        return no_match();
    }
    parse_try_stmt(source, state, pos, budget)
}

fn compound_while(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwWhile) {
        return no_match();
    }
    parse_while_stmt(source, state, pos, budget)
}

pub(super) fn parse_type_alias(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at_soft_keyword(source, state, pos, b"type") || !at(state, pos + 1, TokenKind::Name) {
        return no_match();
    }
    let found = parse_type_params(source, state, pos + 2, budget)?;
    let (params, after) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 2),
    };
    if !at(state, after, TokenKind::Equal) {
        return no_match();
    }
    let found = parse_expression(source, state, after + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let name = store_name(state, pos + 1)?;
    let type_params = add_list(state, &params)?;
    let kind = NodeKind::Stmt(Stmt::TypeAlias {
        name,
        type_params,
        value: value.value,
    });
    finish(state, kind, pos, value.end)
}

pub(super) fn parse_import_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_import_name(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_import_from(source, state, pos, budget)
}

pub(super) fn parse_raise_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = raise_with_exception(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::KwRaise) {
        return no_match();
    }
    let kind = NodeKind::Stmt(Stmt::Raise {
        exc: None,
        cause: None,
    });
    finish(state, kind, pos, pos + 1)
}

fn raise_with_exception(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwRaise) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 1, budget)?;
    let Some(exc) = found else {
        return no_match();
    };
    let found = raise_cause(source, state, exc.end, budget)?;
    let (cause, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, exc.end),
    };
    let kind = NodeKind::Stmt(Stmt::Raise {
        exc: Some(exc.value),
        cause,
    });
    finish(state, kind, pos, end)
}

fn raise_cause(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwFrom) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_del_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwDel) {
        return no_match();
    }
    let found = parse_del_targets(source, state, pos + 1, budget)?;
    let Some(targets) = found else {
        return no_match();
    };
    if !at(state, targets.end, TokenKind::Semi) && !at(state, targets.end, TokenKind::Newline) {
        return no_match();
    }
    let targets_list = add_list(state, &targets.value)?;
    let kind = NodeKind::Stmt(Stmt::Delete {
        targets: targets_list,
    });
    finish(state, kind, pos, targets.end)
}

pub(super) fn parse_yield_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_yield_expr(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    finish(
        state,
        NodeKind::Stmt(Stmt::Expr { value: value.value }),
        pos,
        value.end,
    )
}

pub(super) fn parse_assert_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwAssert) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 1, budget)?;
    let Some(test) = found else {
        return no_match();
    };
    let found = assert_message(source, state, test.end, budget)?;
    let (msg, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, test.end),
    };
    let kind = NodeKind::Stmt(Stmt::Assert {
        test: test.value,
        msg,
    });
    finish(state, kind, pos, end)
}

fn assert_message(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Comma) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_global_stmt(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwGlobal) {
        return no_match();
    }
    let Some(names) = gathered_names(state, pos + 1)? else {
        return no_match();
    };
    let kind = NodeKind::Stmt(Stmt::Global { names: names.list });
    finish(state, kind, pos, names.end)
}

pub(super) fn parse_nonlocal_stmt(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwNonlocal) {
        return no_match();
    }
    let Some(names) = gathered_names(state, pos + 1)? else {
        return no_match();
    };
    let kind = NodeKind::Stmt(Stmt::Nonlocal { names: names.list });
    finish(state, kind, pos, names.end)
}

struct NameSequence {
    items: Vec<TextRange>,
    end: usize,
}

struct GatheredNames {
    list: IdentifierList,
    end: usize,
}

fn gathered_names(state: &mut Parser, pos: usize) -> Result<Option<GatheredNames>, ParseError> {
    if !at(state, pos, TokenKind::Name) {
        return Ok(None);
    }
    let first = node_range(state, pos, pos + 1);
    let sequence = NameSequence {
        items: singleton_range(first),
        end: pos + 1,
    };
    let sequence = repeat_name(state, sequence);
    let list = state.arena.push_identifiers(&sequence.items)?;
    Ok(Some(GatheredNames {
        list,
        end: sequence.end,
    }))
}

fn repeat_name(state: &Parser, sequence: NameSequence) -> NameSequence {
    let mut sequence = sequence;
    loop {
        if !at(state, sequence.end, TokenKind::Comma)
            || !at(state, sequence.end + 1, TokenKind::Name)
        {
            return sequence;
        }
        let range = node_range(state, sequence.end + 1, sequence.end + 2);
        sequence.items.push(range);
        sequence.end += 2;
    }
}

pub(super) fn parse_annotated_rhs(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_yield_expr(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_star_expressions(source, state, pos, budget)
}

pub(super) fn parse_augassign(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    _budget: usize,
) -> Step<Operator> {
    if at(state, pos, TokenKind::PlusEqual) {
        return matched(Operator::Add, pos + 1);
    }
    if at(state, pos, TokenKind::MinEqual) {
        return matched(Operator::Sub, pos + 1);
    }
    if at(state, pos, TokenKind::StarEqual) {
        return matched(Operator::Mult, pos + 1);
    }
    if at(state, pos, TokenKind::AtEqual) {
        return matched(Operator::MatMult, pos + 1);
    }
    if at(state, pos, TokenKind::SlashEqual) {
        return matched(Operator::Div, pos + 1);
    }
    if at(state, pos, TokenKind::PercentEqual) {
        return matched(Operator::Mod, pos + 1);
    }
    if at(state, pos, TokenKind::AmperEqual) {
        return matched(Operator::BitAnd, pos + 1);
    }
    if at(state, pos, TokenKind::VbarEqual) {
        return matched(Operator::BitOr, pos + 1);
    }
    if at(state, pos, TokenKind::CircumflexEqual) {
        return matched(Operator::BitXor, pos + 1);
    }
    if at(state, pos, TokenKind::LeftShiftEqual) {
        return matched(Operator::LShift, pos + 1);
    }
    if at(state, pos, TokenKind::RightShiftEqual) {
        return matched(Operator::RShift, pos + 1);
    }
    if at(state, pos, TokenKind::DoubleStarEqual) {
        return matched(Operator::Pow, pos + 1);
    }
    if at(state, pos, TokenKind::DoubleSlashEqual) {
        return matched(Operator::FloorDiv, pos + 1);
    }
    no_match()
}

fn assignment_marker(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Equal
            | TokenKind::Colon
            | TokenKind::PlusEqual
            | TokenKind::MinEqual
            | TokenKind::StarEqual
            | TokenKind::SlashEqual
            | TokenKind::PercentEqual
            | TokenKind::AmperEqual
            | TokenKind::VbarEqual
            | TokenKind::CircumflexEqual
            | TokenKind::LeftShiftEqual
            | TokenKind::RightShiftEqual
            | TokenKind::DoubleStarEqual
            | TokenKind::DoubleSlashEqual
            | TokenKind::AtEqual
    )
}

fn no_assignment_marker(state: &Parser, pos: usize, budget: usize) -> bool {
    if budget <= 600 {
        return false;
    }
    let mut i = pos;
    while i < state.tokens.len() {
        if i - pos > 16 {
            return false;
        }
        let kind = state.tokens[i].kind;
        if kind == TokenKind::Newline {
            return true;
        }
        if assignment_marker(kind) {
            return false;
        }
        i += 1;
    }
    false
}

pub(super) fn parse_assignment(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if no_assignment_marker(state, pos, budget) {
        return no_match();
    }
    assignment_full(source, state, pos, budget)
}

fn assignment_full(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = annotated_name(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = annotated_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = chained_assignment(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    augmented_assignment(source, state, pos, budget)
}

fn annotated_name(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Name) || !at(state, pos + 1, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 2, budget)?;
    let Some(annotation) = found else {
        return no_match();
    };
    let (value, end) = annotation_value(source, state, annotation.end, budget)?;
    let target = store_name(state, pos)?;
    let kind = NodeKind::Stmt(Stmt::AnnAssign {
        target,
        annotation: annotation.value,
        value,
        simple: 1,
    });
    finish(state, kind, pos, end)
}

fn annotated_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parenthesized_single_target(source, state, pos, budget)?;
    let found = match found {
        Some(hit) => Some(hit),
        None => parse_single_subscript_attribute_target(source, state, pos, budget)?,
    };
    let Some(target) = found else {
        return no_match();
    };
    if !at(state, target.end, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_expression(source, state, target.end + 1, budget)?;
    let Some(annotation) = found else {
        return no_match();
    };
    let (value, end) = annotation_value(source, state, annotation.end, budget)?;
    let kind = NodeKind::Stmt(Stmt::AnnAssign {
        target: target.value,
        annotation: annotation.value,
        value,
        simple: 0,
    });
    finish(state, kind, pos, end)
}

fn parenthesized_single_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_single_target(source, state, pos + 1, budget)?;
    let Some(inner) = found else {
        return no_match();
    };
    if !at(state, inner.end, TokenKind::Rpar) {
        return no_match();
    }
    matched(inner.value, inner.end + 1)
}

fn annotation_value(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<(Option<NodeId>, usize), ParseError> {
    if !at(state, pos, TokenKind::Equal) {
        return Ok((None, pos));
    }
    let found = parse_annotated_rhs(source, state, pos + 1, budget)?;
    match found {
        Some(hit) => Ok((Some(hit.value), hit.end)),
        None => Ok((None, pos)),
    }
}

fn chained_assignment(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let targets = repeat_assigned_target(source, state, budget, empty)?;
    if targets.end == pos {
        return no_match();
    }
    let found = parse_annotated_rhs(source, state, targets.end, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if at(state, value.end, TokenKind::Equal) {
        return no_match();
    }
    let targets = add_list(state, &targets.items)?;
    let kind = NodeKind::Stmt(Stmt::Assign {
        targets,
        value: value.value,
        type_comment: None,
    });
    finish(state, kind, pos, value.end)
}

fn repeat_assigned_target(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        if no_assignment_marker(state, sequence.end, budget) {
            return Ok(sequence);
        }
        let found = parse_star_targets(source, state, sequence.end, budget)?;
        let Some(hit) = found else {
            return Ok(sequence);
        };
        if !at(state, hit.end, TokenKind::Equal) {
            return Ok(sequence);
        }
        sequence.items.push(hit.value);
        sequence.end = hit.end + 1;
    }
}

fn augmented_assignment(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_single_target(source, state, pos, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    let found = parse_augassign(source, state, target.end, budget)?;
    let Some(op) = found else {
        return no_match();
    };
    let found = parse_annotated_rhs(source, state, op.end, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let kind = NodeKind::Stmt(Stmt::AugAssign {
        target: target.value,
        op: op.value,
        value: value.value,
    });
    finish(state, kind, pos, value.end)
}

pub(super) fn parse_return_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwReturn) {
        return no_match();
    }
    let found = parse_star_expressions(source, state, pos + 1, budget)?;
    let (value, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 1),
    };
    finish(state, NodeKind::Stmt(Stmt::Return { value }), pos, end)
}

pub(super) fn parse_break_stmt(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwBreak) {
        return no_match();
    }
    finish(state, NodeKind::Stmt(Stmt::Break), pos, pos + 1)
}

pub(super) fn parse_continue_stmt(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwContinue) {
        return no_match();
    }
    finish(state, NodeKind::Stmt(Stmt::Continue), pos, pos + 1)
}
