use alloc::vec::Vec;

use super::action::{
    add_constant, add_list, add_name, add_number, finish, finish_solid, node_range,
    node_text_range, seq_extend, seq_insert_in_front, singleton_seq, store_name,
};
use super::compound::parse_block;
use super::display::{PairSequence, singleton_optional};
use super::expression::{
    parse_named_expression, parse_star_named_expression, parse_star_named_expressions,
};
use super::string::parse_strings;
use super::{
    Hit, Memoized, Parser, Separated, Sequence, Step, at, at_soft_keyword, descend, first_item,
    left_recursive, matched, memoized, no_match, optional, repeat_separated,
};
use crate::error::ParseError;
use crate::text::TextRange;
use crate::token::TokenKind;
use crate::tree::{
    Expr, ExprContext, Literal, LiteralKind, MatchCase, NodeId, NodeKind, Operator, Pattern, Stmt,
    UnaryOperator,
};

pub(super) fn parse_match_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at_soft_keyword(source, state, pos, b"match") {
        return no_match();
    }
    let found = parse_subject_expr(source, state, pos + 1, budget)?;
    let Some(subject) = found else {
        return no_match();
    };
    if !at(state, subject.end, TokenKind::Colon)
        || !at(state, subject.end + 1, TokenKind::Newline)
        || !at(state, subject.end + 2, TokenKind::Indent)
    {
        return no_match();
    }
    let first = subject.end + 3;
    let empty = Sequence {
        items: Vec::new(),
        end: first,
    };
    let cases = repeat_case_block(source, state, budget, empty)?;
    if cases.end == first || !at(state, cases.end, TokenKind::Dedent) {
        return no_match();
    }
    let cases_list = add_list(state, &cases.items)?;
    let kind = NodeKind::Stmt(Stmt::Match {
        subject: subject.value,
        cases: cases_list,
    });
    finish_solid(state, kind, pos, cases.end + 1)
}

fn repeat_case_block(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_case_block(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items = seq_extend(sequence.items, &singleton_seq(hit.value));
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_subject_expr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = subject_tuple(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_named_expression(source, state, pos, budget)
}

fn subject_tuple(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_star_named_expression(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if !at(state, first.end, TokenKind::Comma) {
        return no_match();
    }
    let found = parse_star_named_expressions(source, state, first.end + 1, budget)?;
    let (items, end) = match found {
        Some(rest) => (seq_insert_in_front(first.value, &rest.value), rest.end),
        None => (singleton_seq(first.value), first.end + 1),
    };
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Load;
    finish(state, NodeKind::Expr(Expr::Tuple { elts, ctx }), pos, end)
}

pub(super) fn parse_case_block(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at_soft_keyword(source, state, pos, b"case") {
        return no_match();
    }
    let found = parse_patterns(source, state, pos + 1, budget)?;
    let Some(pattern) = found else {
        return no_match();
    };
    let found = parse_guard(source, state, pattern.end, budget)?;
    let (guard, after) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pattern.end),
    };
    if !at(state, after, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_block(source, state, after + 1, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let body_list = add_list(state, &body.value)?;
    let kind = NodeKind::MatchCase(MatchCase {
        pattern: pattern.value,
        guard,
        body: body_list,
    });
    finish_solid(state, kind, pos, body.end)
}

pub(super) fn parse_guard(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwIf) {
        return no_match();
    }
    parse_named_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_patterns(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = patterns_sequence(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_pattern(source, state, pos, budget)
}

fn patterns_sequence(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_open_sequence_pattern(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    let patterns = add_list(state, &hit.value)?;
    let kind = NodeKind::Pattern(Pattern::MatchSequence { patterns });
    finish(state, kind, pos, hit.end)
}

pub(super) fn parse_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_as_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_or_pattern(source, state, pos, budget)
}

pub(super) fn parse_as_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_or_pattern(source, state, pos, budget)?;
    let Some(pattern) = found else {
        return no_match();
    };
    if !at(state, pattern.end, TokenKind::KwAs) {
        return no_match();
    }
    let found = parse_pattern_capture_target(source, state, pattern.end + 1, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    let name = node_range(state, target.end - 1, target.end);
    let kind = NodeKind::Pattern(Pattern::MatchAs {
        pattern: Some(pattern.value),
        name: Some(name),
    });
    finish(state, kind, pos, target.end)
}

pub(super) fn parse_or_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_closed_pattern(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = first_item(first.value, first.end);
    let sequence = repeat_separated(source, state, budget, Separated::VbarClosedPattern, start)?;
    if sequence.end == first.end {
        return Ok(Some(first));
    }
    let patterns = add_list(state, &sequence.items)?;
    let kind = NodeKind::Pattern(Pattern::MatchOr { patterns });
    finish(state, kind, pos, sequence.end)
}

pub(super) fn parse_closed_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::ClosedPattern)
}

pub(super) fn closed_pattern_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_literal_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_capture_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_wildcard_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_value_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_group_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_sequence_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_mapping_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_class_pattern(source, state, pos, budget)
}

#[derive(Clone, Copy)]
enum Complex {
    Add,
    Subtract,
}

#[derive(Clone, Copy)]
enum Singleton {
    None,
    True,
    False,
}

fn complex_token(which: Complex) -> TokenKind {
    match which {
        Complex::Add => TokenKind::Plus,
        Complex::Subtract => TokenKind::Minus,
    }
}

fn complex_operator(which: Complex) -> Operator {
    match which {
        Complex::Add => Operator::Add,
        Complex::Subtract => Operator::Sub,
    }
}

fn singleton_token(which: Singleton) -> TokenKind {
    match which {
        Singleton::None => TokenKind::KwNone,
        Singleton::True => TokenKind::KwTrue,
        Singleton::False => TokenKind::KwFalse,
    }
}

fn singleton_kind(which: Singleton) -> LiteralKind {
    match which {
        Singleton::None => LiteralKind::None,
        Singleton::True => LiteralKind::True,
        Singleton::False => LiteralKind::False,
    }
}

pub(super) fn parse_literal_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = signed_number_alone(source, state, pos, budget)?;
    if let Some(hit) = found {
        return match_value(state, pos, &hit);
    }
    let found = parse_complex_number(source, state, pos, budget)?;
    if let Some(hit) = found {
        return match_value(state, pos, &hit);
    }
    let found = parse_strings(source, state, pos, budget)?;
    if let Some(hit) = found {
        return match_value(state, pos, &hit);
    }
    let found = match_singleton(state, pos, Singleton::None)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = match_singleton(state, pos, Singleton::True)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    match_singleton(state, pos, Singleton::False)
}

fn match_value(state: &mut Parser, pos: usize, value: &Hit<NodeId>) -> Step<NodeId> {
    let kind = NodeKind::Pattern(Pattern::MatchValue { value: value.value });
    finish(state, kind, pos, value.end)
}

fn match_singleton(state: &mut Parser, pos: usize, which: Singleton) -> Step<NodeId> {
    if !at(state, pos, singleton_token(which)) {
        return no_match();
    }
    let value = Literal {
        range: node_range(state, pos, pos + 1),
        kind: singleton_kind(which),
    };
    finish(
        state,
        NodeKind::Pattern(Pattern::MatchSingleton { value }),
        pos,
        pos + 1,
    )
}

fn signed_number_alone(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_signed_number(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::Plus) || at(state, hit.end, TokenKind::Minus) {
        return no_match();
    }
    Ok(Some(hit))
}

pub(super) fn parse_literal_expr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = signed_number_alone(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_complex_number(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = literal_strings(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = constant_singleton(state, pos, Singleton::None)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = constant_singleton(state, pos, Singleton::True)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    constant_singleton(state, pos, Singleton::False)
}

fn literal_strings(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::String)
        && !at(state, pos, TokenKind::FstringStart)
        && !at(state, pos, TokenKind::TstringStart)
    {
        return no_match();
    }
    parse_strings(source, state, pos, budget)
}

fn constant_singleton(state: &mut Parser, pos: usize, which: Singleton) -> Step<NodeId> {
    if !at(state, pos, singleton_token(which)) {
        return no_match();
    }
    add_constant(state, singleton_kind(which), pos)
}

pub(super) fn parse_complex_number(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = complex(source, state, pos, budget, Complex::Add)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    complex(source, state, pos, budget, Complex::Subtract)
}

fn complex(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: Complex,
) -> Step<NodeId> {
    let found = parse_signed_real_number(source, state, pos, budget)?;
    let Some(real) = found else {
        return no_match();
    };
    if !at(state, real.end, complex_token(which)) {
        return no_match();
    }
    let found = parse_imaginary_number(source, state, real.end + 1, budget)?;
    let Some(imag) = found else {
        return no_match();
    };
    let kind = NodeKind::Expr(Expr::BinOp {
        left: real.value,
        op: complex_operator(which),
        right: imag.value,
    });
    finish(state, kind, pos, imag.end)
}

pub(super) fn parse_signed_number(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if at(state, pos, TokenKind::Number) {
        return add_number(source, state, pos);
    }
    negated_number(source, state, pos)
}

fn negated_number(source: &[u8], state: &mut Parser, pos: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Minus) || !at(state, pos + 1, TokenKind::Number) {
        return no_match();
    }
    let found = add_number(source, state, pos + 1)?;
    let Some(number) = found else {
        return no_match();
    };
    negate(state, pos, &number)
}

fn negate(state: &mut Parser, pos: usize, operand: &Hit<NodeId>) -> Step<NodeId> {
    let kind = NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::USub,
        operand: operand.value,
    });
    finish(state, kind, pos, operand.end)
}

pub(super) fn parse_signed_real_number(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_real_number(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::Minus) {
        return no_match();
    }
    let found = parse_real_number(source, state, pos + 1, budget)?;
    let Some(real) = found else {
        return no_match();
    };
    negate(state, pos, &real)
}

pub(super) fn parse_real_number(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Number) {
        return no_match();
    }
    add_number(source, state, pos)
}

pub(super) fn parse_imaginary_number(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Number) {
        return no_match();
    }
    add_number(source, state, pos)
}

pub(super) fn parse_capture_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_pattern_capture_target(source, state, pos, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    let name = node_range(state, pos, target.end);
    let kind = NodeKind::Pattern(Pattern::MatchAs {
        pattern: None,
        name: Some(name),
    });
    finish(state, kind, pos, target.end)
}

pub(super) fn parse_pattern_capture_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if at_soft_keyword(source, state, pos, b"_") || !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    if followed_by_pattern_stop(state, pos + 1) {
        return no_match();
    }
    let name = store_name(state, pos)?;
    matched(name, pos + 1)
}

fn followed_by_pattern_stop(state: &Parser, pos: usize) -> bool {
    at(state, pos, TokenKind::Dot)
        || at(state, pos, TokenKind::Lpar)
        || at(state, pos, TokenKind::Equal)
}

pub(super) fn parse_wildcard_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at_soft_keyword(source, state, pos, b"_") || at(state, pos + 1, TokenKind::Equal) {
        return no_match();
    }
    let kind = NodeKind::Pattern(Pattern::MatchAs {
        pattern: None,
        name: None,
    });
    finish(state, kind, pos, pos + 1)
}

pub(super) fn parse_value_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_attr(source, state, pos, budget)?;
    let Some(attr) = found else {
        return no_match();
    };
    if followed_by_pattern_stop(state, attr.end) {
        return no_match();
    }
    let kind = NodeKind::Pattern(Pattern::MatchValue { value: attr.value });
    finish(state, kind, pos, attr.end)
}

pub(super) fn parse_attr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    left_recursive(source, state, pos, budget, Memoized::Attr)
}

pub(super) fn attr_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_name_or_attr(source, state, pos, budget)?;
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

pub(super) fn parse_name_or_attr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_attr(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    let name = add_name(state, ExprContext::Load, pos)?;
    matched(name, pos + 1)
}

pub(super) fn parse_group_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_pattern(source, state, pos + 1, budget)?;
    let Some(inner) = found else {
        return no_match();
    };
    if !at(state, inner.end, TokenKind::Rpar) {
        return no_match();
    }
    matched(inner.value, inner.end + 1)
}

pub(super) fn parse_sequence_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = bracket_sequence(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parenthesized_sequence(source, state, pos, budget)
}

fn bracket_sequence(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_maybe_sequence_pattern(source, state, pos + 1, budget)?;
    let (items, after) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, after, TokenKind::Rsqb) {
        return no_match();
    }
    let patterns = add_list(state, &items)?;
    let kind = NodeKind::Pattern(Pattern::MatchSequence { patterns });
    finish(state, kind, pos, after + 1)
}

fn parenthesized_sequence(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_open_sequence_pattern(source, state, pos + 1, budget)?;
    let (items, after) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, after, TokenKind::Rpar) {
        return no_match();
    }
    let patterns = add_list(state, &items)?;
    let kind = NodeKind::Pattern(Pattern::MatchSequence { patterns });
    finish(state, kind, pos, after + 1)
}

pub(super) fn parse_open_sequence_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_maybe_star_pattern(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if !at(state, first.end, TokenKind::Comma) {
        return no_match();
    }
    let found = parse_maybe_sequence_pattern(source, state, first.end + 1, budget)?;
    match found {
        Some(rest) => matched(seq_insert_in_front(first.value, &rest.value), rest.end),
        None => matched(singleton_seq(first.value), first.end + 1),
    }
}

pub(super) fn parse_maybe_sequence_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_maybe_star_pattern(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence =
        repeat_maybe_star_pattern(source, state, budget, first_item(first.value, first.end))?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched(sequence.items, end)
}

fn repeat_maybe_star_pattern(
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
        let found = parse_maybe_star_pattern(source, state, sequence.end + 1, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_maybe_star_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_star_pattern(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_pattern(source, state, pos, budget)
}

pub(super) fn parse_star_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::StarPattern)
}

pub(super) fn star_pattern_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = star_capture(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    star_wildcard(source, state, pos, budget)
}

fn star_capture(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Star) {
        return no_match();
    }
    let found = parse_pattern_capture_target(source, state, pos + 1, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    let name = node_range(state, target.end - 1, target.end);
    let kind = NodeKind::Pattern(Pattern::MatchStar { name: Some(name) });
    finish(state, kind, pos, target.end)
}

fn star_wildcard(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Star) {
        return no_match();
    }
    let found = parse_wildcard_pattern(source, state, pos + 1, budget)?;
    let Some(wildcard) = found else {
        return no_match();
    };
    let kind = NodeKind::Pattern(Pattern::MatchStar { name: None });
    finish(state, kind, pos, wildcard.end)
}

pub(super) fn parse_mapping_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    if at(state, pos + 1, TokenKind::Rbrace) {
        return mapping_node(state, pos, pos + 2, &empty_pairs(), None);
    }
    let found = mapping_rest_only(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = mapping_items_rest(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    mapping_items_only(source, state, pos, budget)
}

fn no_arguments() -> ClassArguments {
    ClassArguments {
        patterns: Vec::new(),
        keywords: empty_pairs(),
    }
}

fn empty_pairs() -> (Vec<Option<NodeId>>, Vec<NodeId>) {
    (Vec::new(), Vec::new())
}

fn mapping_rest_only(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_double_star_pattern(source, state, pos + 1, budget)?;
    let Some(rest) = found else {
        return no_match();
    };
    let end = optional(state, rest.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rbrace) {
        return no_match();
    }
    let name = node_range(state, rest.end - 1, rest.end);
    mapping_node(state, pos, end + 1, &empty_pairs(), Some(name))
}

fn mapping_items_rest(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_items_pattern(source, state, pos + 1, budget)?;
    let Some(items) = found else {
        return no_match();
    };
    if !at(state, items.end, TokenKind::Comma) {
        return no_match();
    }
    let found = parse_double_star_pattern(source, state, items.end + 1, budget)?;
    let Some(rest) = found else {
        return no_match();
    };
    let end = optional(state, rest.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rbrace) {
        return no_match();
    }
    let name = node_range(state, rest.end - 1, rest.end);
    mapping_node(state, pos, end + 1, &items.value, Some(name))
}

fn mapping_items_only(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_items_pattern(source, state, pos + 1, budget)?;
    let Some(items) = found else {
        return no_match();
    };
    let end = optional(state, items.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rbrace) {
        return no_match();
    }
    mapping_node(state, pos, end + 1, &items.value, None)
}

fn mapping_node(
    state: &mut Parser,
    pos: usize,
    end: usize,
    items: &(Vec<Option<NodeId>>, Vec<NodeId>),
    rest: Option<TextRange>,
) -> Step<NodeId> {
    let keys = present_nodes(&items.0);
    let keys = add_list(state, &keys)?;
    let patterns = add_list(state, &items.1)?;
    let kind = NodeKind::Pattern(Pattern::MatchMapping {
        keys,
        patterns,
        rest,
    });
    finish(state, kind, pos, end)
}

fn present_nodes(items: &[Option<NodeId>]) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut index = 0;
    while index < items.len() {
        let item = items[index];
        if let Some(node) = item {
            found.push(node);
        }
        index += 1;
    }
    found
}

#[derive(Clone, Copy)]
enum PairItem {
    KeyValue,
    Keyword,
}

fn parse_pair_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: PairItem,
) -> Step<(Option<NodeId>, NodeId)> {
    match which {
        PairItem::KeyValue => parse_key_value_pattern(source, state, pos, budget),
        PairItem::Keyword => parse_keyword_pattern(source, state, pos, budget),
    }
}

fn gather_pairs(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: PairItem,
) -> Step<(Vec<Option<NodeId>>, Vec<NodeId>)> {
    let found = parse_pair_item(source, state, pos, budget, which)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = PairSequence {
        keys: singleton_optional(first.value.0),
        values: singleton_seq(first.value.1),
        end: first.end,
    };
    let sequence = repeat_pair_item(source, state, budget, which, start)?;
    matched((sequence.keys, sequence.values), sequence.end)
}

fn repeat_pair_item(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    which: PairItem,
    sequence: PairSequence,
) -> Result<PairSequence, ParseError> {
    let mut sequence = sequence;
    loop {
        if !at(state, sequence.end, TokenKind::Comma) {
            return Ok(sequence);
        }
        let found = parse_pair_item(source, state, sequence.end + 1, budget, which)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.keys.push(hit.value.0);
                sequence.values.push(hit.value.1);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_items_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<Option<NodeId>>, Vec<NodeId>)> {
    let budget = descend(state, pos, budget)?;
    gather_pairs(source, state, pos, budget, PairItem::KeyValue)
}

pub(super) fn parse_key_value_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Option<NodeId>, NodeId)> {
    let budget = descend(state, pos, budget)?;
    let found = key_literal_or_attr(source, state, pos, budget)?;
    let Some(key) = found else {
        return no_match();
    };
    if !at(state, key.end, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_pattern(source, state, key.end + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    matched((Some(key.value), value.value), value.end)
}

fn key_literal_or_attr(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_literal_expr(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_attr(source, state, pos, budget)
}

pub(super) fn parse_double_star_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::DoubleStar) {
        return no_match();
    }
    parse_pattern_capture_target(source, state, pos + 1, budget)
}

pub(super) fn parse_class_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = class_without_arguments(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = class_positional(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = class_keywords(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    class_positional_keywords(source, state, pos, budget)
}

fn class_head(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_name_or_attr(source, state, pos, budget)?;
    let Some(cls) = found else {
        return no_match();
    };
    if !at(state, cls.end, TokenKind::Lpar) {
        return no_match();
    }
    matched(cls.value, cls.end + 1)
}

fn class_without_arguments(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = class_head(source, state, pos, budget)?;
    let Some(cls) = found else {
        return no_match();
    };
    if !at(state, cls.end, TokenKind::Rpar) {
        return no_match();
    }
    class_node(state, pos, cls.end + 1, cls.value, &no_arguments())
}

fn class_positional(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = class_head(source, state, pos, budget)?;
    let Some(cls) = found else {
        return no_match();
    };
    let found = parse_positional_patterns(source, state, cls.end, budget)?;
    let Some(patterns) = found else {
        return no_match();
    };
    let end = optional(state, patterns.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    let arguments = ClassArguments {
        patterns: patterns.value,
        keywords: empty_pairs(),
    };
    class_node(state, pos, end + 1, cls.value, &arguments)
}

fn class_keywords(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = class_head(source, state, pos, budget)?;
    let Some(cls) = found else {
        return no_match();
    };
    let found = parse_keyword_patterns(source, state, cls.end, budget)?;
    let Some(keywords) = found else {
        return no_match();
    };
    let end = optional(state, keywords.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    let arguments = ClassArguments {
        patterns: Vec::new(),
        keywords: keywords.value,
    };
    class_node(state, pos, end + 1, cls.value, &arguments)
}

fn class_positional_keywords(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = class_head(source, state, pos, budget)?;
    let Some(cls) = found else {
        return no_match();
    };
    let found = parse_positional_patterns(source, state, cls.end, budget)?;
    let Some(patterns) = found else {
        return no_match();
    };
    if !at(state, patterns.end, TokenKind::Comma) {
        return no_match();
    }
    let found = parse_keyword_patterns(source, state, patterns.end + 1, budget)?;
    let Some(keywords) = found else {
        return no_match();
    };
    let end = optional(state, keywords.end, TokenKind::Comma);
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    let arguments = ClassArguments {
        patterns: patterns.value,
        keywords: keywords.value,
    };
    class_node(state, pos, end + 1, cls.value, &arguments)
}

struct ClassArguments {
    patterns: Vec<NodeId>,
    keywords: (Vec<Option<NodeId>>, Vec<NodeId>),
}

fn class_node(
    state: &mut Parser,
    pos: usize,
    end: usize,
    cls: NodeId,
    arguments: &ClassArguments,
) -> Step<NodeId> {
    let patterns = add_list(state, &arguments.patterns)?;
    let names = keyword_ranges(state, &arguments.keywords.0);
    let kwd_attrs = state.arena.push_identifiers(&names)?;
    let kwd_patterns = add_list(state, &arguments.keywords.1)?;
    let kind = NodeKind::Pattern(Pattern::MatchClass {
        cls,
        patterns,
        kwd_attrs,
        kwd_patterns,
    });
    finish(state, kind, pos, end)
}

fn keyword_ranges(state: &Parser, keys: &[Option<NodeId>]) -> Vec<TextRange> {
    let mut ranges = Vec::new();
    let mut index = 0;
    while index < keys.len() {
        let item = keys[index];
        if let Some(key) = item {
            ranges.push(node_text_range(state, key));
        }
        index += 1;
    }
    ranges
}

pub(super) fn parse_positional_patterns(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_pattern(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence =
        repeat_positional_pattern(source, state, budget, first_item(first.value, first.end))?;
    matched(sequence.items, sequence.end)
}

fn repeat_positional_pattern(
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
        let found = parse_pattern(source, state, sequence.end + 1, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_keyword_patterns(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<Option<NodeId>>, Vec<NodeId>)> {
    let budget = descend(state, pos, budget)?;
    gather_pairs(source, state, pos, budget, PairItem::Keyword)
}

pub(super) fn parse_keyword_pattern(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Option<NodeId>, NodeId)> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Name) || !at(state, pos + 1, TokenKind::Equal) {
        return no_match();
    }
    let found = parse_pattern(source, state, pos + 2, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let name = add_name(state, ExprContext::Load, pos)?;
    matched((Some(name), value.value), value.end)
}
