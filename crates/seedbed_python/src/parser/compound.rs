use alloc::vec::Vec;

use super::action::{add_list, finish, finish_solid, node_range, seq_extend, singleton_seq};
use super::expression::{
    parse_expression, parse_expressions, parse_named_expression, parse_star_expressions,
};
use super::statement::{parse_simple_stmts, parse_statements};
use super::target::{parse_star_target, parse_star_targets};
use super::{
    Memo, Memoized, Parser, Separated, Sequence, Step, at, descend, first_item, forced, matched,
    memo_get, no_match, repeat_separated,
};
use crate::error::ParseError;
use crate::text::TextRange;
use crate::token::TokenKind;
use crate::tree::{ExceptHandler, NodeId, NodeKind, Stmt, WithItem};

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

#[derive(Clone, Copy)]
enum Flavor {
    Plain,
    Async,
}

struct ForParts {
    target: NodeId,
    iter: NodeId,
    body: Vec<NodeId>,
    flavor: Flavor,
}

struct WithClauses {
    items: Vec<NodeId>,
    body: Vec<NodeId>,
}

struct TryParts {
    body: Vec<NodeId>,
    handlers: Vec<NodeId>,
    star: bool,
}

struct TryTail {
    orelse: Vec<NodeId>,
    finalbody: Vec<NodeId>,
    end: usize,
}

fn after_keyword(pos: usize, flavor: Flavor) -> usize {
    match flavor {
        Flavor::Plain => pos + 1,
        Flavor::Async => pos + 2,
    }
}

fn flavor_at(state: &Parser, pos: usize, keyword: TokenKind) -> Option<Flavor> {
    if at(state, pos, keyword) {
        return Some(Flavor::Plain);
    }
    if at(state, pos, TokenKind::KwAsync) && at(state, pos + 1, keyword) {
        return Some(Flavor::Async);
    }
    None
}

pub(super) fn parse_for_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let Some(flavor) = flavor_at(state, pos, TokenKind::KwFor) else {
        return no_match();
    };
    let found = for_header(source, state, after_keyword(pos, flavor), budget)?;
    let Some(header) = found else {
        return no_match();
    };
    let found = parse_block(source, state, header.end, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let parts = ForParts {
        target: header.value.0,
        iter: header.value.1,
        body: body.value,
        flavor,
    };
    let found = parse_else_block(source, state, body.end, budget)?;
    match found {
        Some(hit) => finish_for(state, pos, &parts, &hit.value, hit.end),
        None => finish_for(state, pos, &parts, &Vec::new(), body.end),
    }
}

fn for_header(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(NodeId, NodeId)> {
    let found = parse_star_targets(source, state, pos, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    if !at(state, target.end, TokenKind::KwIn) {
        return no_match();
    }
    let found = parse_star_expressions(source, state, target.end + 1, budget)?;
    let Some(iter) = found else {
        return no_match();
    };
    if !at(state, iter.end, TokenKind::Colon) {
        return no_match();
    }
    matched((target.value, iter.value), iter.end + 1)
}

fn finish_for(
    state: &mut Parser,
    pos: usize,
    parts: &ForParts,
    orelse: &[NodeId],
    end: usize,
) -> Step<NodeId> {
    let body = add_list(state, &parts.body)?;
    let orelse = add_list(state, orelse)?;
    let kind = match parts.flavor {
        Flavor::Plain => NodeKind::Stmt(Stmt::For {
            target: parts.target,
            iter: parts.iter,
            body,
            orelse,
            type_comment: None,
        }),
        Flavor::Async => NodeKind::Stmt(Stmt::AsyncFor {
            target: parts.target,
            iter: parts.iter,
            body,
            orelse,
            type_comment: None,
        }),
    };
    finish_solid(state, kind, pos, end)
}

pub(super) fn parse_with_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let Some(flavor) = flavor_at(state, pos, TokenKind::KwWith) else {
        return no_match();
    };
    let found = with_clauses(source, state, after_keyword(pos, flavor), budget)?;
    let Some(clauses) = found else {
        return no_match();
    };
    let items = add_list(state, &clauses.value.items)?;
    let body = add_list(state, &clauses.value.body)?;
    let kind = match flavor {
        Flavor::Plain => NodeKind::Stmt(Stmt::With {
            items,
            body,
            type_comment: None,
        }),
        Flavor::Async => NodeKind::Stmt(Stmt::AsyncWith {
            items,
            body,
            type_comment: None,
        }),
    };
    finish_solid(state, kind, pos, clauses.end)
}

fn with_clauses(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<WithClauses> {
    let found = with_parenthesised_head(source, state, pos, budget)?;
    let mut block_tried = None;
    if let Some(head) = found {
        block_tried = Some(head.end);
        let found = parse_block(source, state, head.end, budget)?;
        if let Some(body) = found {
            let clauses = WithClauses {
                items: head.value,
                body: body.value,
            };
            return matched(clauses, body.end);
        }
    }
    let found = with_plain_head(source, state, pos, budget)?;
    let Some(head) = found else {
        return no_match();
    };
    if block_was_tried(block_tried, head.end) {
        return no_match();
    }
    let found = parse_block(source, state, head.end, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let clauses = WithClauses {
        items: head.value,
        body: body.value,
    };
    matched(clauses, body.end)
}

fn block_was_tried(tried: Option<usize>, end: usize) -> bool {
    match tried {
        Some(position) => position == end,
        None => false,
    }
}

fn with_parenthesised_head(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = with_items(source, state, pos + 1, budget)?;
    let Some(items) = found else {
        return no_match();
    };
    let close = if at(state, items.end, TokenKind::Comma) {
        items.end + 1
    } else {
        items.end
    };
    if !at(state, close, TokenKind::Rpar) || !at(state, close + 1, TokenKind::Colon) {
        return no_match();
    }
    matched(items.value, close + 2)
}

fn with_plain_head(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let found = with_items(source, state, pos, budget)?;
    let Some(items) = found else {
        return no_match();
    };
    if !at(state, items.end, TokenKind::Colon) {
        return no_match();
    }
    matched(items.value, items.end + 1)
}

fn with_items(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<Vec<NodeId>> {
    let found = parse_with_item(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = first_item(first.value, first.end);
    let sequence = repeat_separated(source, state, budget, Separated::CommaWithItem, start)?;
    matched(sequence.items, sequence.end)
}

pub(super) fn parse_with_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_expression(source, state, pos, budget)?;
    let Some(context) = found else {
        return no_match();
    };
    let found = with_item_target(source, state, context.end, budget)?;
    let Some(target) = found else {
        let kind = NodeKind::WithItem(WithItem {
            context_expr: context.value,
            optional_vars: None,
        });
        return finish(state, kind, pos, context.end);
    };
    let kind = NodeKind::WithItem(WithItem {
        context_expr: context.value,
        optional_vars: Some(target.value),
    });
    finish(state, kind, pos, target.end)
}

fn with_item_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwAs) {
        return no_match();
    }
    let found = parse_star_target(source, state, pos + 1, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    let closes = at(state, target.end, TokenKind::Comma)
        || at(state, target.end, TokenKind::Rpar)
        || at(state, target.end, TokenKind::Colon);
    if !closes {
        return no_match();
    }
    Ok(Some(target))
}

pub(super) fn parse_try_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwTry) {
        return no_match();
    }
    let after = forced(state, pos + 1, TokenKind::Colon)?;
    let found = parse_block(source, state, after, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let found = parse_finally_block(source, state, body.end, budget)?;
    if let Some(finalbody) = found {
        let tail = TryTail {
            orelse: Vec::new(),
            finalbody: finalbody.value,
            end: finalbody.end,
        };
        let parts = TryParts {
            body: body.value,
            handlers: Vec::new(),
            star: false,
        };
        return finish_try(state, pos, &parts, &tail);
    }
    let empty = Sequence {
        items: Vec::new(),
        end: body.end,
    };
    let handlers = repeat_except_block(source, state, budget, empty)?;
    if handlers.end > body.end {
        let tail = try_tail(source, state, budget, handlers.end)?;
        let parts = TryParts {
            body: body.value,
            handlers: handlers.items,
            star: false,
        };
        return finish_try(state, pos, &parts, &tail);
    }
    let empty = Sequence {
        items: Vec::new(),
        end: body.end,
    };
    let handlers = repeat_except_star_block(source, state, budget, empty)?;
    if handlers.end == body.end {
        return no_match();
    }
    let tail = try_tail(source, state, budget, handlers.end)?;
    let parts = TryParts {
        body: body.value,
        handlers: handlers.items,
        star: true,
    };
    finish_try(state, pos, &parts, &tail)
}

fn repeat_except_block(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_except_block(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items = seq_extend(sequence.items, &singleton_seq(hit.value));
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn repeat_except_star_block(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_except_star_block(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items = seq_extend(sequence.items, &singleton_seq(hit.value));
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn try_tail(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    pos: usize,
) -> Result<TryTail, ParseError> {
    let found = parse_else_block(source, state, pos, budget)?;
    let (orelse, after_else) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos),
    };
    let found = parse_finally_block(source, state, after_else, budget)?;
    match found {
        Some(hit) => Ok(TryTail {
            orelse,
            finalbody: hit.value,
            end: hit.end,
        }),
        None => Ok(TryTail {
            orelse,
            finalbody: Vec::new(),
            end: after_else,
        }),
    }
}

fn finish_try(state: &mut Parser, pos: usize, parts: &TryParts, tail: &TryTail) -> Step<NodeId> {
    let body = add_list(state, &parts.body)?;
    let handlers = add_list(state, &parts.handlers)?;
    let orelse = add_list(state, &tail.orelse)?;
    let finalbody = add_list(state, &tail.finalbody)?;
    let kind = if parts.star {
        NodeKind::Stmt(Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        })
    } else {
        NodeKind::Stmt(Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        })
    };
    finish_solid(state, kind, pos, tail.end)
}

pub(super) fn parse_except_block(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = except_type(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = except_named(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = except_types(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    except_bare(source, state, pos, budget)
}

pub(super) fn parse_except_star_block(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = except_star_type(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = except_star_named(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    except_star_types(source, state, pos, budget)
}

fn except_type(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) {
        return no_match();
    }
    type_clause(source, state, pos, budget, pos + 1)
}

fn except_named(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) {
        return no_match();
    }
    named_clause(source, state, pos, budget, pos + 1)
}

fn except_types(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) {
        return no_match();
    }
    types_clause(source, state, pos, budget, pos + 1)
}

fn except_bare(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) || !at(state, pos + 1, TokenKind::Colon) {
        return no_match();
    }
    handler_body(source, state, pos, budget, (None, None, pos + 2))
}

fn except_star_type(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) || !at(state, pos + 1, TokenKind::Star) {
        return no_match();
    }
    type_clause(source, state, pos, budget, pos + 2)
}

fn except_star_named(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) || !at(state, pos + 1, TokenKind::Star) {
        return no_match();
    }
    named_clause(source, state, pos, budget, pos + 2)
}

fn except_star_types(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwExcept) || !at(state, pos + 1, TokenKind::Star) {
        return no_match();
    }
    types_clause(source, state, pos, budget, pos + 2)
}

fn type_clause(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    start: usize,
) -> Step<NodeId> {
    let found = parse_expression(source, state, start, budget)?;
    let Some(kind) = found else {
        return no_match();
    };
    if !at(state, kind.end, TokenKind::Colon) {
        return no_match();
    }
    let parts = (Some(kind.value), None, kind.end + 1);
    handler_body(source, state, pos, budget, parts)
}

fn named_clause(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    start: usize,
) -> Step<NodeId> {
    let found = parse_expression(source, state, start, budget)?;
    let Some(kind) = found else {
        return no_match();
    };
    if !at(state, kind.end, TokenKind::KwAs)
        || !at(state, kind.end + 1, TokenKind::Name)
        || !at(state, kind.end + 2, TokenKind::Colon)
    {
        return no_match();
    }
    let name = node_range(state, kind.end + 1, kind.end + 2);
    let parts = (Some(kind.value), Some(name), kind.end + 3);
    handler_body(source, state, pos, budget, parts)
}

fn types_clause(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    start: usize,
) -> Step<NodeId> {
    let found = parse_expressions(source, state, start, budget)?;
    let Some(kinds) = found else {
        return no_match();
    };
    if !at(state, kinds.end, TokenKind::Colon) {
        return no_match();
    }
    if expression_ends_at(state, start, kinds.end) {
        return no_match();
    }
    let parts = (Some(kinds.value), None, kinds.end + 1);
    handler_body(source, state, pos, budget, parts)
}

fn expression_ends_at(state: &Parser, start: usize, end: usize) -> bool {
    match memo_get(state, start, Memoized::Expression) {
        Memo::Matched { end: matched, .. } => matched == end,
        Memo::NoMatch | Memo::Unknown => false,
    }
}

fn handler_body(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    parts: (Option<NodeId>, Option<TextRange>, usize),
) -> Step<NodeId> {
    let found = parse_block(source, state, parts.2, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let body_list = add_list(state, &body.value)?;
    let kind = NodeKind::ExceptHandler(ExceptHandler::ExceptHandler {
        type_: parts.0,
        name: parts.1,
        body: body_list,
    });
    finish_solid(state, kind, pos, body.end)
}

pub(super) fn parse_finally_block(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwFinally) {
        return no_match();
    }
    let after = forced(state, pos + 1, TokenKind::Colon)?;
    parse_block(source, state, after, budget)
}
