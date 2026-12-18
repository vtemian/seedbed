use alloc::vec::Vec;

use super::action::{
    add_cmp_operators, add_constant, add_list, add_name, add_number, add_optional_list,
    empty_arguments, finish, seq_insert_in_front, singleton_seq, store_name,
};
use super::argument::{parse_args, parse_starred_expression};
use super::comprehension::parse_for_if_clauses;
use super::display::{parse_double_starred_kvpairs, parse_kvpair, parse_slice};
use super::lambda::parse_lambda_params;
use super::string::parse_strings;
use super::{
    Memoized, Parser, Separated, Sequence, Step, at, descend, first_item, left_recursive, matched,
    memoized, no_match, optional, repeat_separated, separator,
};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{
    BoolOperator, CmpOperator, Expr, ExprContext, LiteralKind, NodeId, NodeKind, Operator,
    UnaryOperator,
};

#[derive(Clone, Copy)]
enum Unary {
    Not,
    Plus,
    Minus,
    Invert,
}

struct Comparisons {
    ops: Vec<CmpOperator>,
    comparators: Vec<NodeId>,
    end: usize,
}

pub(super) fn parse_star_expressions(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = star_expressions_tuple(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = star_expressions_single(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_star_expression(source, state, pos, budget)
}

fn star_expressions_tuple(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_star_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let after_first = first.end;
    if !at(state, after_first, TokenKind::Comma) {
        return no_match();
    }
    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::CommaStarExpression,
        first_item(first.value, first.end),
    )?;
    if sequence.end == after_first {
        return no_match();
    }
    let end = optional(state, sequence.end, TokenKind::Comma);
    let elts = add_list(state, &sequence.items)?;
    let ctx = ExprContext::Load;
    finish(state, NodeKind::Expr(Expr::Tuple { elts, ctx }), pos, end)
}

fn star_expressions_single(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_star_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if !at(state, first.end, TokenKind::Comma) {
        return no_match();
    }
    let elts = add_list(state, &singleton_seq(first.value))?;
    let ctx = ExprContext::Load;
    finish(
        state,
        NodeKind::Expr(Expr::Tuple { elts, ctx }),
        pos,
        first.end + 1,
    )
}

pub(super) fn parse_star_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::StarExpression)
}

pub(super) fn star_expression_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = starred(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_expression(source, state, pos, budget)
}

fn starred(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Star) {
        return no_match();
    }
    let found = parse_bitwise_or(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let ctx = ExprContext::Load;
    finish(
        state,
        NodeKind::Expr(Expr::Starred {
            value: value.value,
            ctx,
        }),
        pos,
        value.end,
    )
}

pub(super) fn parse_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::Expression)
}

#[inline]
fn can_try_primary(state: &Parser, pos: usize, budget: usize) -> bool {
    budget >= 16
        && !at(state, pos, TokenKind::KwAwait)
        && !at(state, pos, TokenKind::KwNot)
        && !at(state, pos, TokenKind::Plus)
        && !at(state, pos, TokenKind::Minus)
        && !at(state, pos, TokenKind::Tilde)
}

#[inline]
fn ends_expression(state: &Parser, pos: usize) -> bool {
    at(state, pos, TokenKind::Comma)
        || at(state, pos, TokenKind::Rpar)
        || at(state, pos, TokenKind::Newline)
        || at(state, pos, TokenKind::Rbrace)
        || at(state, pos, TokenKind::Rsqb)
        || at(state, pos, TokenKind::Colon)
}

#[inline]
fn closing_delimiter(state: &Parser, pos: usize, budget: usize) -> bool {
    budget > 32
        && (at(state, pos, TokenKind::Rpar)
            || at(state, pos, TokenKind::Rsqb)
            || at(state, pos, TokenKind::Rbrace))
}

pub(super) fn expression_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if closing_delimiter(state, pos, budget) {
        return no_match();
    }
    if can_try_primary(state, pos, budget) {
        let found = parse_primary(source, state, pos, budget - 14)?;
        if let Some(hit) = found
            && ends_expression(state, hit.end)
        {
            return Ok(Some(hit));
        }
    }
    expression_full(source, state, pos, budget)
}

fn expression_full(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = conditional(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_lambdef(source, state, pos, budget)
}

fn conditional_body(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    disjunction_raw(source, state, pos, budget)
}

fn conditional(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = conditional_body(source, state, pos, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    if !at(state, body.end, TokenKind::KwIf) {
        return Ok(Some(body));
    }
    let found = parse_disjunction(source, state, body.end + 1, budget)?;
    let Some(test) = found else {
        return Ok(Some(body));
    };
    if !at(state, test.end, TokenKind::KwElse) {
        return Ok(Some(body));
    }
    let found = parse_expression(source, state, test.end + 1, budget)?;
    let Some(orelse) = found else {
        return Ok(Some(body));
    };
    let kind = NodeKind::Expr(Expr::IfExp {
        test: test.value,
        body: body.value,
        orelse: orelse.value,
    });
    finish(state, kind, pos, orelse.end)
}

pub(super) fn parse_named_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_assignment_expression(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    expression_without_walrus(source, state, pos, budget)
}

fn expression_without_walrus(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_expression(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::ColonEqual) {
        return no_match();
    }
    Ok(Some(hit))
}

pub(super) fn parse_assignment_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Name) || !at(state, pos + 1, TokenKind::ColonEqual) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 2, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let target = store_name(state, pos)?;
    let kind = NodeKind::Expr(Expr::NamedExpr {
        target,
        value: value.value,
    });
    finish(state, kind, pos, value.end)
}

pub(super) fn parse_disjunction(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::Disjunction)
}

pub(super) fn disjunction_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    bool_op(source, state, pos, budget, BoolOperator::Or)
}

pub(super) fn parse_conjunction(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    conjunction_raw(source, state, pos, budget)
}

pub(super) fn conjunction_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    bool_op(source, state, pos, budget, BoolOperator::And)
}

fn bool_operand(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    op: BoolOperator,
) -> Step<NodeId> {
    match op {
        BoolOperator::And => parse_inversion(source, state, pos, budget),
        BoolOperator::Or => parse_conjunction(source, state, pos, budget),
    }
}

fn bool_separator(op: BoolOperator) -> Separated {
    match op {
        BoolOperator::And => Separated::AndInversion,
        BoolOperator::Or => Separated::OrConjunction,
    }
}

fn bool_op(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    op: BoolOperator,
) -> Step<NodeId> {
    let found = bool_operand(source, state, pos, budget, op)?;
    let Some(first) = found else {
        return no_match();
    };
    let which = bool_separator(op);
    if !at(state, first.end, separator(which)) {
        return Ok(Some(first));
    }
    let sequence = repeat_separated(
        source,
        state,
        budget,
        which,
        first_item(first.value, first.end),
    )?;
    if sequence.items.len() < 2 {
        return Ok(Some(first));
    }
    let end = sequence.end;
    let values = add_list(state, &sequence.items)?;
    finish(state, NodeKind::Expr(Expr::BoolOp { op, values }), pos, end)
}

pub(super) fn parse_inversion(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    inversion_raw(source, state, pos, budget)
}

pub(super) fn inversion_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = unary(source, state, pos, budget, Unary::Not)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_comparison(source, state, pos, budget)
}

fn unary_token(which: Unary) -> TokenKind {
    match which {
        Unary::Not => TokenKind::KwNot,
        Unary::Plus => TokenKind::Plus,
        Unary::Minus => TokenKind::Minus,
        Unary::Invert => TokenKind::Tilde,
    }
}

fn unary_operator(which: Unary) -> UnaryOperator {
    match which {
        Unary::Not => UnaryOperator::Not,
        Unary::Plus => UnaryOperator::UAdd,
        Unary::Minus => UnaryOperator::USub,
        Unary::Invert => UnaryOperator::Invert,
    }
}

#[inline]
fn unary(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: Unary,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, unary_token(which)) {
        return no_match();
    }
    let found = match which {
        Unary::Not => parse_inversion(source, state, pos + 1, budget)?,
        Unary::Plus | Unary::Minus | Unary::Invert => parse_factor(source, state, pos + 1, budget)?,
    };
    let Some(operand) = found else {
        return no_match();
    };
    let kind = NodeKind::Expr(Expr::UnaryOp {
        op: unary_operator(which),
        operand: operand.value,
    });
    finish(state, kind, pos, operand.end)
}

pub(super) fn parse_comparison(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    compare(source, state, pos, budget)
}

#[inline]
fn can_skip_comparison(state: &Parser, pos: usize, budget: usize) -> bool {
    budget > 1
        && !at(state, pos, TokenKind::EqEqual)
        && !at(state, pos, TokenKind::NotEqual)
        && !at(state, pos, TokenKind::LessEqual)
        && !at(state, pos, TokenKind::Less)
        && !at(state, pos, TokenKind::GreaterEqual)
        && !at(state, pos, TokenKind::Greater)
        && !at(state, pos, TokenKind::KwNot)
        && !at(state, pos, TokenKind::KwIn)
        && !at(state, pos, TokenKind::KwIs)
}

fn compare(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_bitwise_or(source, state, pos, budget)?;
    let Some(left) = found else {
        return no_match();
    };
    if can_skip_comparison(state, left.end, budget) {
        return Ok(Some(left));
    }
    compare_tail(source, state, pos, budget, left)
}

fn compare_tail(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    left: super::Hit<NodeId>,
) -> Step<NodeId> {
    let Some(first) = parse_compare_op_bitwise_or_pair(source, state, left.end, budget)? else {
        return Ok(Some(left));
    };
    if first.end <= left.end {
        return Ok(Some(left));
    }
    if can_skip_comparison(state, first.end, budget) {
        return finish_compare(
            state,
            left.value,
            &[first.value.0],
            &[first.value.1],
            (pos, first.end),
        );
    }
    let mut pairs = Comparisons {
        ops: Vec::new(),
        comparators: Vec::new(),
        end: first.end,
    };
    pairs.ops.push(first.value.0);
    pairs.comparators.push(first.value.1);
    let pairs = repeat_compare_pair(source, state, budget, pairs)?;
    if pairs.end == left.end {
        return Ok(Some(left));
    }
    finish_compare(
        state,
        left.value,
        &pairs.ops,
        &pairs.comparators,
        (pos, pairs.end),
    )
}

fn finish_compare(
    state: &mut Parser,
    left: NodeId,
    ops: &[CmpOperator],
    comparators: &[NodeId],
    span: (usize, usize),
) -> Step<NodeId> {
    let ops = add_cmp_operators(state, ops)?;
    let comparators = add_list(state, comparators)?;
    let kind = NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    });
    finish(state, kind, span.0, span.1)
}

fn repeat_compare_pair(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    pairs: Comparisons,
) -> Result<Comparisons, ParseError> {
    let mut pairs = pairs;
    loop {
        let found = parse_compare_op_bitwise_or_pair(source, state, pairs.end, budget)?;
        match found {
            Some(hit) if hit.end > pairs.end => {
                pairs.ops.push(hit.value.0);
                pairs.comparators.push(hit.value.1);
                pairs.end = hit.end;
            }
            Some(_) | None => return Ok(pairs),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Compare {
    Eq,
    NotEq,
    LtE,
    Lt,
    GtE,
    Gt,
    NotIn,
    In,
    IsNot,
    Is,
}

fn compare_first_token(which: Compare) -> TokenKind {
    match which {
        Compare::Eq => TokenKind::EqEqual,
        Compare::NotEq => TokenKind::NotEqual,
        Compare::LtE => TokenKind::LessEqual,
        Compare::Lt => TokenKind::Less,
        Compare::GtE => TokenKind::GreaterEqual,
        Compare::Gt => TokenKind::Greater,
        Compare::NotIn => TokenKind::KwNot,
        Compare::In => TokenKind::KwIn,
        Compare::IsNot | Compare::Is => TokenKind::KwIs,
    }
}

fn compare_second_token(which: Compare) -> Option<TokenKind> {
    match which {
        Compare::NotIn => Some(TokenKind::KwIn),
        Compare::IsNot => Some(TokenKind::KwNot),
        Compare::Eq
        | Compare::NotEq
        | Compare::LtE
        | Compare::Lt
        | Compare::GtE
        | Compare::Gt
        | Compare::In
        | Compare::Is => None,
    }
}

fn compare_operator(which: Compare) -> CmpOperator {
    match which {
        Compare::Eq => CmpOperator::Eq,
        Compare::NotEq => CmpOperator::NotEq,
        Compare::LtE => CmpOperator::LtE,
        Compare::Lt => CmpOperator::Lt,
        Compare::GtE => CmpOperator::GtE,
        Compare::Gt => CmpOperator::Gt,
        Compare::NotIn => CmpOperator::NotIn,
        Compare::In => CmpOperator::In,
        Compare::IsNot => CmpOperator::IsNot,
        Compare::Is => CmpOperator::Is,
    }
}

fn compare_operand_start(state: &Parser, pos: usize, which: Compare) -> Option<usize> {
    match compare_second_token(which) {
        None => Some(pos + 1),
        Some(second) if at(state, pos + 1, second) => Some(pos + 2),
        Some(_) => None,
    }
}

fn compare_pair(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: Compare,
) -> Step<(CmpOperator, NodeId)> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, compare_first_token(which)) {
        return no_match();
    }
    let Some(start) = compare_operand_start(state, pos, which) else {
        return no_match();
    };
    let found = parse_bitwise_or(source, state, start, budget)?;
    let Some(operand) = found else {
        return no_match();
    };
    matched((compare_operator(which), operand.value), operand.end)
}

#[derive(Clone, Copy)]
enum BinaryLevel {
    BitwiseOr,
    BitwiseXor,
    BitwiseAnd,
    ShiftExpr,
    Sum,
    Term,
}

#[inline]
fn next_operator(state: &Parser, pos: usize, level: BinaryLevel) -> Option<Operator> {
    match level {
        BinaryLevel::BitwiseOr => {
            if at(state, pos, TokenKind::Vbar) {
                Some(Operator::BitOr)
            } else {
                None
            }
        }
        BinaryLevel::BitwiseXor => {
            if at(state, pos, TokenKind::Circumflex) {
                Some(Operator::BitXor)
            } else {
                None
            }
        }
        BinaryLevel::BitwiseAnd => {
            if at(state, pos, TokenKind::Amper) {
                Some(Operator::BitAnd)
            } else {
                None
            }
        }
        BinaryLevel::ShiftExpr => {
            if at(state, pos, TokenKind::LeftShift) {
                Some(Operator::LShift)
            } else if at(state, pos, TokenKind::RightShift) {
                Some(Operator::RShift)
            } else {
                None
            }
        }
        BinaryLevel::Sum => {
            if at(state, pos, TokenKind::Plus) {
                Some(Operator::Add)
            } else if at(state, pos, TokenKind::Minus) {
                Some(Operator::Sub)
            } else {
                None
            }
        }
        BinaryLevel::Term => {
            if at(state, pos, TokenKind::Star) {
                Some(Operator::Mult)
            } else if at(state, pos, TokenKind::Slash) {
                Some(Operator::Div)
            } else if at(state, pos, TokenKind::DoubleSlash) {
                Some(Operator::FloorDiv)
            } else if at(state, pos, TokenKind::Percent) {
                Some(Operator::Mod)
            } else if at(state, pos, TokenKind::At) {
                Some(Operator::MatMult)
            } else {
                None
            }
        }
    }
}

#[inline]
fn binary_right(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    level: BinaryLevel,
) -> Step<NodeId> {
    match level {
        BinaryLevel::BitwiseOr => parse_bitwise_xor(source, state, pos, budget),
        BinaryLevel::BitwiseXor => parse_bitwise_and(source, state, pos, budget),
        BinaryLevel::BitwiseAnd => parse_shift_expr(source, state, pos, budget),
        BinaryLevel::ShiftExpr => parse_sum(source, state, pos, budget),
        BinaryLevel::Sum => parse_term(source, state, pos, budget),
        BinaryLevel::Term => parse_factor(source, state, pos, budget),
    }
}

#[inline]
fn binary_more(
    source: &[u8],
    state: &mut Parser,
    start: (usize, Option<super::Hit<NodeId>>),
    budget: usize,
    level: BinaryLevel,
) -> Step<NodeId> {
    let (pos, first) = start;
    let Some(mut left) = first else {
        return no_match();
    };
    if left.end <= pos {
        return no_match();
    }
    loop {
        let Some(op) = next_operator(state, left.end, level) else {
            return Ok(Some(left));
        };
        let Some(right) = binary_right(source, state, left.end + 1, budget, level)? else {
            return Ok(Some(left));
        };
        let kind = NodeKind::Expr(Expr::BinOp {
            left: left.value,
            op,
            right: right.value,
        });
        let Some(next) = finish(state, kind, pos, right.end)? else {
            return no_match();
        };
        left = next;
    }
}

pub(super) fn parse_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::BitwiseOr)
}

pub(super) fn bitwise_or_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let first = parse_bitwise_xor(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::BitwiseOr)
}

#[inline]
pub(super) fn parse_bitwise_xor(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let first = parse_bitwise_and(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::BitwiseXor)
}

#[inline]
pub(super) fn parse_bitwise_and(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let first = parse_shift_expr(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::BitwiseAnd)
}

#[inline]
pub(super) fn parse_shift_expr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let first = parse_sum(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::ShiftExpr)
}

#[inline]
pub(super) fn parse_sum(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let first = parse_term(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::Sum)
}

#[inline]
pub(super) fn parse_term(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let first = parse_factor(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::Term)
}

pub(super) fn parse_factor(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    factor_raw(source, state, pos, budget)
}

pub(super) fn factor_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = unary(source, state, pos, budget, Unary::Plus)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = unary(source, state, pos, budget, Unary::Minus)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = unary(source, state, pos, budget, Unary::Invert)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_power(source, state, pos, budget)
}

pub(super) fn parse_power(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    power_operator(source, state, pos, budget)
}

fn power_operator(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_await_primary(source, state, pos, budget)?;
    let Some(left) = found else {
        return no_match();
    };
    if !at(state, left.end, TokenKind::DoubleStar) {
        return Ok(Some(left));
    }
    let found = parse_factor(source, state, left.end + 1, budget)?;
    let Some(right) = found else {
        return Ok(Some(left));
    };
    let kind = NodeKind::Expr(Expr::BinOp {
        left: left.value,
        op: Operator::Pow,
        right: right.value,
    });
    finish(state, kind, pos, right.end)
}

pub(super) fn parse_await_primary(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    await_primary_raw(source, state, pos, budget)
}

pub(super) fn await_primary_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = awaited(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_primary(source, state, pos, budget)
}

fn awaited(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwAwait) {
        return no_match();
    }
    let found = parse_primary(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    finish(
        state,
        NodeKind::Expr(Expr::Await { value: value.value }),
        pos,
        value.end,
    )
}

pub(super) fn parse_primary(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    left_recursive(source, state, pos, budget, Memoized::Primary)
}

pub(super) fn primary_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = attribute(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = call_with_generator(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = call(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = subscript(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_atom(source, state, pos, budget)
}

fn attribute(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_primary(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !at(state, value.end, TokenKind::Dot) || !at(state, value.end + 1, TokenKind::Name) {
        return no_match();
    }
    let attr = state.tokens[value.end + 1].range;
    let kind = NodeKind::Expr(Expr::Attribute {
        value: value.value,
        attr,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, value.end + 2)
}

fn call_with_generator(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_primary(source, state, pos, budget)?;
    let Some(func) = found else {
        return no_match();
    };
    let found = parse_genexp(source, state, func.end, budget)?;
    let Some(generator) = found else {
        return no_match();
    };
    let args = add_list(state, &singleton_seq(generator.value))?;
    let keywords = add_list(state, &Vec::new())?;
    let kind = NodeKind::Expr(Expr::Call {
        func: func.value,
        args,
        keywords,
    });
    finish(state, kind, pos, generator.end)
}

fn cached_argument(state: &Parser, pos: usize, budget: usize) -> Option<super::Hit<NodeId>> {
    if budget <= 32 || at(state, pos, TokenKind::Rpar) || at(state, pos, TokenKind::Star) {
        return None;
    }
    let super::Memo::Matched { node, end } = super::memo_get(state, pos, Memoized::Expression)
    else {
        return None;
    };
    if !at(state, end, TokenKind::Rpar) || at(state, pos + 1, TokenKind::ColonEqual) {
        return None;
    }
    Some(super::Hit { value: node, end })
}

fn call(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_primary(source, state, pos, budget)?;
    let Some(func) = found else {
        return no_match();
    };
    if !at(state, func.end, TokenKind::Lpar) {
        return no_match();
    }
    let start = func.end + 1;
    if let Some(hit) = cached_argument(state, start, budget) {
        let args = add_list(state, &[hit.value])?;
        let keywords = add_list(state, &Vec::new())?;
        let kind = NodeKind::Expr(Expr::Call {
            func: func.value,
            args,
            keywords,
        });
        return finish(state, kind, pos, hit.end + 1);
    }
    let found = parse_arguments(source, state, start, budget)?;
    let (args, keywords, after) = match found {
        Some(hit) => (hit.value.0, hit.value.1, hit.end),
        None => (Vec::new(), Vec::new(), start),
    };
    if !at(state, after, TokenKind::Rpar) {
        return no_match();
    }
    let args = add_list(state, &args)?;
    let keywords = add_list(state, &keywords)?;
    let kind = NodeKind::Expr(Expr::Call {
        func: func.value,
        args,
        keywords,
    });
    finish(state, kind, pos, after + 1)
}

fn subscript(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_primary(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !at(state, value.end, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_slices(source, state, value.end + 1, budget)?;
    let Some(slice) = found else {
        return no_match();
    };
    if !at(state, slice.end, TokenKind::Rsqb) {
        return no_match();
    }
    let kind = NodeKind::Expr(Expr::Subscript {
        value: value.value,
        slice: slice.value,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, slice.end + 1)
}

pub(super) fn parse_atom(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if at(state, pos, TokenKind::Name) {
        let node = add_name(state, ExprContext::Load, pos)?;
        return matched(node, pos + 1);
    }
    if at(state, pos, TokenKind::KwTrue) {
        return add_constant(state, LiteralKind::True, pos);
    }
    if at(state, pos, TokenKind::KwFalse) {
        return add_constant(state, LiteralKind::False, pos);
    }
    if at(state, pos, TokenKind::KwNone) {
        return add_constant(state, LiteralKind::None, pos);
    }
    let found = atom_strings(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if at(state, pos, TokenKind::Number) {
        return add_number(source, state, pos);
    }
    let found = atom_parenthesized(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = atom_bracketed(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = atom_braced(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if at(state, pos, TokenKind::Ellipsis) {
        return add_constant(state, LiteralKind::Ellipsis, pos);
    }
    no_match()
}

fn atom_strings(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::String)
        && !at(state, pos, TokenKind::FstringStart)
        && !at(state, pos, TokenKind::TstringStart)
    {
        return no_match();
    }
    parse_strings(source, state, pos, budget)
}

fn atom_parenthesized(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_tuple(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_group(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_genexp(source, state, pos, budget)
}

fn atom_bracketed(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_list(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_listcomp(source, state, pos, budget)
}

fn atom_braced(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_dict(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_set(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_dictcomp(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_setcomp(source, state, pos, budget)
}

pub(super) fn parse_group(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = group_inner(source, state, pos + 1, budget)?;
    let Some(inner) = found else {
        return no_match();
    };
    if !at(state, inner.end, TokenKind::Rpar) {
        return no_match();
    }
    matched(inner.value, inner.end + 1)
}

fn group_inner(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_yield_expr(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_named_expression(source, state, pos, budget)
}

pub(super) fn parse_lambdef(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwLambda) {
        return no_match();
    }
    let found = parse_lambda_params(source, state, pos + 1, budget)?;
    let (params, colon) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 1),
    };
    if !at(state, colon, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_expression(source, state, colon + 1, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let args = match params {
        Some(args) => args,
        None => empty_arguments(state, pos + 1)?,
    };
    let kind = NodeKind::Expr(Expr::Lambda {
        args,
        body: body.value,
    });
    finish(state, kind, pos, body.end)
}

pub(super) fn parse_compare_op_bitwise_or_pair(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    let budget = descend(state, pos, budget)?;
    let found = parse_eq_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_noteq_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_lte_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_lt_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_gte_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_gt_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_notin_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_in_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_isnot_bitwise_or(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_is_bitwise_or(source, state, pos, budget)
}

pub(super) fn parse_tuple(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = tuple_items(source, state, pos + 1, budget)?;
    let (items, end) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Load;
    finish(
        state,
        NodeKind::Expr(Expr::Tuple { elts, ctx }),
        pos,
        end + 1,
    )
}

fn tuple_items(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<Vec<NodeId>> {
    let found = parse_star_named_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if !at(state, first.end, TokenKind::Comma) {
        return no_match();
    }
    let found = parse_star_named_expressions(source, state, first.end + 1, budget)?;
    match found {
        Some(rest) => matched(seq_insert_in_front(first.value, &rest.value), rest.end),
        None => matched(singleton_seq(first.value), first.end + 1),
    }
}

pub(super) fn parse_list(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_star_named_expressions(source, state, pos + 1, budget)?;
    let (items, end) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rsqb) {
        return no_match();
    }
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Load;
    finish(
        state,
        NodeKind::Expr(Expr::List { elts, ctx }),
        pos,
        end + 1,
    )
}

pub(super) fn parse_set(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_star_named_expressions(source, state, pos + 1, budget)?;
    let Some(items) = found else {
        return no_match();
    };
    if !at(state, items.end, TokenKind::Rbrace) {
        return no_match();
    }
    let elts = add_list(state, &items.value)?;
    finish(
        state,
        NodeKind::Expr(Expr::Set { elts }),
        pos,
        items.end + 1,
    )
}

pub(super) fn parse_slices(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = single_slice(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    slices_tuple(source, state, pos, budget)
}

fn single_slice(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_slice(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::Comma) {
        return no_match();
    }
    Ok(Some(hit))
}

fn slices_tuple(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = slice_or_starred(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::CommaSliceOrStarred,
        first_item(first.value, first.end),
    )?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    let elts = add_list(state, &sequence.items)?;
    let ctx = ExprContext::Load;
    finish(state, NodeKind::Expr(Expr::Tuple { elts, ctx }), pos, end)
}

pub(super) fn slice_or_starred(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_slice(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_starred_expression(source, state, pos, budget)
}

pub(super) fn parse_genexp(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = genexp_element(source, state, pos + 1, budget)?;
    let Some(elt) = found else {
        return no_match();
    };
    let found = parse_for_if_clauses(source, state, elt.end, budget)?;
    let Some(clauses) = found else {
        return no_match();
    };
    if !at(state, clauses.end, TokenKind::Rpar) {
        return no_match();
    }
    let generators = add_list(state, &clauses.value)?;
    let kind = NodeKind::Expr(Expr::GeneratorExp {
        elt: elt.value,
        generators,
    });
    finish(state, kind, pos, clauses.end + 1)
}

fn genexp_element(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_assignment_expression(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    expression_without_walrus(source, state, pos, budget)
}

pub(super) fn parse_listcomp(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_named_expression(source, state, pos + 1, budget)?;
    let Some(elt) = found else {
        return no_match();
    };
    let found = parse_for_if_clauses(source, state, elt.end, budget)?;
    let Some(clauses) = found else {
        return no_match();
    };
    if !at(state, clauses.end, TokenKind::Rsqb) {
        return no_match();
    }
    let generators = add_list(state, &clauses.value)?;
    let kind = NodeKind::Expr(Expr::ListComp {
        elt: elt.value,
        generators,
    });
    finish(state, kind, pos, clauses.end + 1)
}

pub(super) fn parse_dict(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_double_starred_kvpairs(source, state, pos + 1, budget)?;
    let (keys, values, end) = match found {
        Some(hit) => (hit.value.0, hit.value.1, hit.end),
        None => (Vec::new(), Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rbrace) {
        return no_match();
    }
    let keys = add_optional_list(state, &keys)?;
    let values = add_list(state, &values)?;
    finish(
        state,
        NodeKind::Expr(Expr::Dict { keys, values }),
        pos,
        end + 1,
    )
}

pub(super) fn parse_dictcomp(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_kvpair(source, state, pos + 1, budget)?;
    let Some(pair) = found else {
        return no_match();
    };
    let (Some(key), value) = pair.value else {
        return no_match();
    };
    let found = parse_for_if_clauses(source, state, pair.end, budget)?;
    let Some(clauses) = found else {
        return no_match();
    };
    if !at(state, clauses.end, TokenKind::Rbrace) {
        return no_match();
    }
    let generators = add_list(state, &clauses.value)?;
    let kind = NodeKind::Expr(Expr::DictComp {
        key,
        value,
        generators,
    });
    finish(state, kind, pos, clauses.end + 1)
}

pub(super) fn parse_setcomp(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_named_expression(source, state, pos + 1, budget)?;
    let Some(elt) = found else {
        return no_match();
    };
    let found = parse_for_if_clauses(source, state, elt.end, budget)?;
    let Some(clauses) = found else {
        return no_match();
    };
    if !at(state, clauses.end, TokenKind::Rbrace) {
        return no_match();
    }
    let generators = add_list(state, &clauses.value)?;
    let kind = NodeKind::Expr(Expr::SetComp {
        elt: elt.value,
        generators,
    });
    finish(state, kind, pos, clauses.end + 1)
}

pub(super) fn parse_arguments(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    if budget > 32 && at(state, pos, TokenKind::Rpar) {
        return no_match();
    }
    let budget = descend(state, pos, budget)?;
    let found = parse_args(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    let end = optional(state, hit.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    matched(hit.value, end)
}

pub(super) fn parse_yield_expr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = yield_from(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    yield_value(source, state, pos, budget)
}

fn yield_from(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwYield) || !at(state, pos + 1, TokenKind::KwFrom) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 2, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let kind = NodeKind::Expr(Expr::YieldFrom { value: value.value });
    finish(state, kind, pos, value.end)
}

fn yield_value(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwYield) {
        return no_match();
    }
    let found = parse_star_expressions(source, state, pos + 1, budget)?;
    let (value, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 1),
    };
    finish(state, NodeKind::Expr(Expr::Yield { value }), pos, end)
}

pub(super) fn parse_eq_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::Eq)
}

pub(super) fn parse_noteq_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::NotEq)
}

pub(super) fn parse_lte_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::LtE)
}

pub(super) fn parse_lt_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::Lt)
}

pub(super) fn parse_gte_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::GtE)
}

pub(super) fn parse_gt_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::Gt)
}

pub(super) fn parse_notin_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::NotIn)
}

pub(super) fn parse_in_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::In)
}

pub(super) fn parse_isnot_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::IsNot)
}

pub(super) fn parse_is_bitwise_or(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(CmpOperator, NodeId)> {
    compare_pair(source, state, pos, budget, Compare::Is)
}

pub(super) fn parse_expressions(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = expressions_tuple(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = expressions_single(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_expression(source, state, pos, budget)
}

fn expressions_tuple(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let after_first = first.end;
    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::CommaExpression,
        first_item(first.value, first.end),
    )?;
    if sequence.end == after_first {
        return no_match();
    }
    let end = optional(state, sequence.end, TokenKind::Comma);
    let elts = add_list(state, &sequence.items)?;
    let ctx = ExprContext::Load;
    finish(state, NodeKind::Expr(Expr::Tuple { elts, ctx }), pos, end)
}

fn expressions_single(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if !at(state, first.end, TokenKind::Comma) {
        return no_match();
    }
    let elts = add_list(state, &singleton_seq(first.value))?;
    let ctx = ExprContext::Load;
    finish(
        state,
        NodeKind::Expr(Expr::Tuple { elts, ctx }),
        pos,
        first.end + 1,
    )
}

pub(super) fn parse_star_named_expressions(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_star_named_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence =
        repeat_star_named_expression(source, state, budget, first_item(first.value, first.end))?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched(sequence.items, end)
}

fn repeat_star_named_expression(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        if !at(state, sequence.end, TokenKind::Comma) {
            return Ok(sequence);
        }
        let found = parse_star_named_expression(source, state, sequence.end + 1, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_star_named_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = starred(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_named_expression(source, state, pos, budget)
}
