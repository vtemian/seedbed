use alloc::vec::Vec;

use super::action::{add_list, empty_arguments, finish_solid};
use super::compound::{parse_block, parse_decorators};
use super::expression::{parse_arguments, parse_expression};
use super::parameter::parse_params;
use super::type_param::parse_type_params;
use super::{Parser, Step, at, descend, matched, no_match};
use crate::text::TextRange;
use crate::token::TokenKind;
use crate::tree::{NodeId, NodeKind, Stmt};

struct FunctionParts {
    is_async: bool,
    name: TextRange,
    params: Option<NodeId>,
    returns: Option<NodeId>,
    type_params: Vec<NodeId>,
    body: Vec<NodeId>,
}

struct FunctionHead {
    start: usize,
    next: usize,
    is_async: bool,
    name: TextRange,
    type_params: Vec<NodeId>,
    params: Option<NodeId>,
    empty_at: usize,
}

struct ClassArguments {
    bases: Vec<NodeId>,
    keywords: Vec<NodeId>,
}

struct ClassParts {
    name: TextRange,
    bases: Vec<NodeId>,
    keywords: Vec<NodeId>,
    type_params: Vec<NodeId>,
    body: Vec<NodeId>,
}

pub(super) fn parse_function_def(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_decorators(source, state, pos, budget)?;
    let Some(decorators) = found else {
        return parse_function_def_raw(source, state, pos, budget);
    };
    let budget = descend(state, decorators.end, budget)?;
    function_with_decorators(source, state, decorators.end, budget, &decorators.value)
}

pub(super) fn parse_function_def_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    function_with_decorators(source, state, pos, budget, &Vec::new())
}

fn function_with_decorators(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    decorators: &[NodeId],
) -> Step<NodeId> {
    let is_async = at(state, pos, TokenKind::KwAsync);
    let def = if is_async { pos + 1 } else { pos };
    if !at(state, def, TokenKind::KwDef) || !at(state, def + 1, TokenKind::Name) {
        return no_match();
    }
    let name = super::token_at(state, def + 1).range;
    let found = parse_type_params(source, state, def + 2, budget)?;
    let (type_params, lpar) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), def + 2),
    };
    let head = FunctionHead {
        start: pos,
        next: lpar,
        is_async,
        name,
        type_params,
        params: None,
        empty_at: lpar,
    };
    function_parameters(source, state, budget, decorators, head)
}

fn function_parameters(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    decorators: &[NodeId],
    head: FunctionHead,
) -> Step<NodeId> {
    let lpar = head.next;
    if !at(state, lpar, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_params(source, state, lpar + 1, budget)?;
    let (params, rpar) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, lpar + 1),
    };
    if !at(state, rpar, TokenKind::Rpar) {
        return no_match();
    }
    let head = FunctionHead {
        start: head.start,
        next: rpar + 1,
        is_async: head.is_async,
        name: head.name,
        type_params: head.type_params,
        params,
        empty_at: lpar + 1,
    };
    function_tail(source, state, budget, decorators, head)
}

fn function_tail(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    decorators: &[NodeId],
    head: FunctionHead,
) -> Step<NodeId> {
    let pos = head.next;
    let found = function_returns(source, state, pos, budget)?;
    let (returns, colon) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos),
    };
    if !at(state, colon, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_func_type_comment(source, state, colon + 1, budget)?;
    let body_start = match found {
        Some(hit) => hit.end,
        None => colon + 1,
    };
    let found = parse_block(source, state, body_start, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let parts = FunctionParts {
        is_async: head.is_async,
        name: head.name,
        params: head.params,
        returns,
        type_params: head.type_params,
        body: body.value,
    };
    finish_function(
        state,
        &parts,
        decorators,
        (head.start, body.end),
        head.empty_at,
    )
}

fn function_returns(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Rarrow) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}

fn finish_function(
    state: &mut Parser,
    parts: &FunctionParts,
    decorators: &[NodeId],
    span: (usize, usize),
    empty_at: usize,
) -> Step<NodeId> {
    let (start, end) = span;
    let args = match parts.params {
        Some(args) => args,
        None => empty_arguments(state, empty_at)?,
    };
    let body = add_list(state, &parts.body)?;
    let decorator_list = add_list(state, decorators)?;
    let type_params = add_list(state, &parts.type_params)?;
    let kind = if parts.is_async {
        NodeKind::Stmt(Stmt::AsyncFunctionDef {
            name: parts.name,
            args,
            body,
            decorator_list,
            returns: parts.returns,
            type_comment: None,
            type_params,
        })
    } else {
        NodeKind::Stmt(Stmt::FunctionDef {
            name: parts.name,
            args,
            body,
            decorator_list,
            returns: parts.returns,
            type_comment: None,
            type_params,
        })
    };
    finish_solid(state, kind, start, end)
}

pub(super) fn parse_func_type_comment(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    no_match()
}

pub(super) fn parse_class_def(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_decorators(source, state, pos, budget)?;
    let Some(decorators) = found else {
        return parse_class_def_raw(source, state, pos, budget);
    };
    let budget = descend(state, decorators.end, budget)?;
    class_with_decorators(source, state, decorators.end, budget, &decorators.value)
}

pub(super) fn parse_class_def_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    class_with_decorators(source, state, pos, budget, &Vec::new())
}

fn class_with_decorators(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    decorators: &[NodeId],
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwClass) || !at(state, pos + 1, TokenKind::Name) {
        return no_match();
    }
    let name = super::token_at(state, pos + 1).range;
    let found = parse_type_params(source, state, pos + 2, budget)?;
    let (type_params, lpar) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 2),
    };
    let found = class_arguments(source, state, lpar, budget)?;
    let (arguments, colon) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (
            ClassArguments {
                bases: Vec::new(),
                keywords: Vec::new(),
            },
            lpar,
        ),
    };
    if !at(state, colon, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_block(source, state, colon + 1, budget)?;
    let Some(body) = found else {
        return no_match();
    };
    let parts = ClassParts {
        name,
        bases: arguments.bases,
        keywords: arguments.keywords,
        type_params,
        body: body.value,
    };
    finish_class(state, &parts, decorators, (pos, body.end))
}

fn class_arguments(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<ClassArguments> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_arguments(source, state, pos + 1, budget)?;
    let (arguments, after) = match found {
        Some(hit) => (hit.value, hit.end),
        None => ((Vec::new(), Vec::new()), pos + 1),
    };
    if !at(state, after, TokenKind::Rpar) {
        return no_match();
    }
    matched(class_arguments_of(arguments), after + 1)
}

fn class_arguments_of(arguments: (Vec<NodeId>, Vec<NodeId>)) -> ClassArguments {
    let (bases, keywords) = arguments;
    ClassArguments { bases, keywords }
}

fn finish_class(
    state: &mut Parser,
    parts: &ClassParts,
    decorators: &[NodeId],
    span: (usize, usize),
) -> Step<NodeId> {
    let (start, end) = span;
    let bases = add_list(state, &parts.bases)?;
    let keywords = add_list(state, &parts.keywords)?;
    let body = add_list(state, &parts.body)?;
    let decorator_list = add_list(state, decorators)?;
    let type_params = add_list(state, &parts.type_params)?;
    let kind = NodeKind::Stmt(Stmt::ClassDef {
        name: parts.name,
        bases,
        keywords,
        body,
        decorator_list,
        type_params,
    });
    finish_solid(state, kind, start, end)
}
