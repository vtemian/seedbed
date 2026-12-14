use alloc::vec::Vec;

use super::action::{add_list, add_node, finish, node_range, node_text_range, singleton_seq};
use super::{
    Memoized, Parser, Separated, Step, at, descend, first_item, left_recursive, matched, no_match,
    optional, repeat_separated,
};
use crate::error::ParseError;
use crate::text::TextRange;
use crate::token::TokenKind;
use crate::tree::{Alias, Expr, ExprContext, NodeId, NodeKind, Stmt};

pub(super) fn parse_import_name(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwImport) {
        return no_match();
    }
    let found = parse_dotted_as_names(source, state, pos + 1, budget)?;
    let Some(names) = found else {
        return no_match();
    };
    let list = add_list(state, &names.value)?;
    finish(
        state,
        NodeKind::Stmt(Stmt::Import { names: list }),
        pos,
        names.end,
    )
}

pub(super) fn parse_import_from(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = import_from_module(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    import_from_dots(source, state, pos, budget)
}

fn skip_dots(state: &Parser, pos: usize, count: usize) -> Result<(usize, usize), ParseError> {
    let mut at_pos = pos;
    let mut dots = count;
    loop {
        let width = if at(state, at_pos, TokenKind::Dot) {
            1
        } else if at(state, at_pos, TokenKind::Ellipsis) {
            3
        } else {
            return Ok((at_pos, dots));
        };
        match dots.checked_add(width) {
            Some(next) => dots = next,
            None => return Err(ParseError::TooLarge),
        }
        at_pos += 1;
    }
}

fn level_of(count: usize) -> Result<u32, ParseError> {
    let Ok(level) = u32::try_from(count) else {
        return Err(ParseError::TooLarge);
    };
    Ok(level)
}

fn import_from_module(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwFrom) {
        return no_match();
    }
    let (after_dots, count) = skip_dots(state, pos + 1, 0)?;
    let found = parse_dotted_name(source, state, after_dots, budget)?;
    let Some(module) = found else {
        return no_match();
    };
    if !at(state, module.end, TokenKind::KwImport) {
        return no_match();
    }
    let found = parse_import_from_targets(source, state, module.end + 1, budget)?;
    let Some(targets) = found else {
        return no_match();
    };
    let names = add_list(state, &targets.value)?;
    let kind = NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(node_text_range(state, module.value)),
        names,
        level: Some(level_of(count)?),
    });
    finish(state, kind, pos, targets.end)
}

fn import_from_dots(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwFrom) {
        return no_match();
    }
    let (after_dots, count) = skip_dots(state, pos + 1, 0)?;
    if after_dots == pos + 1 || !at(state, after_dots, TokenKind::KwImport) {
        return no_match();
    }
    let found = parse_import_from_targets(source, state, after_dots + 1, budget)?;
    let Some(targets) = found else {
        return no_match();
    };
    let names = add_list(state, &targets.value)?;
    let kind = NodeKind::Stmt(Stmt::ImportFrom {
        module: None,
        names,
        level: Some(level_of(count)?),
    });
    finish(state, kind, pos, targets.end)
}

pub(super) fn parse_import_from_targets(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = targets_parenthesised(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = targets_plain(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    targets_star(state, pos)
}

fn targets_parenthesised(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_import_from_as_names(source, state, pos + 1, budget)?;
    let Some(names) = found else {
        return no_match();
    };
    let after = optional(state, names.end, TokenKind::Comma);
    if !at(state, after, TokenKind::Rpar) {
        return no_match();
    }
    matched(names.value, after + 1)
}

fn targets_plain(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let found = parse_import_from_as_names(source, state, pos, budget)?;
    let Some(names) = found else {
        return no_match();
    };
    if at(state, names.end, TokenKind::Comma) {
        return no_match();
    }
    Ok(Some(names))
}

fn targets_star(state: &mut Parser, pos: usize) -> Step<Vec<NodeId>> {
    if !at(state, pos, TokenKind::Star) {
        return no_match();
    }
    let kind = NodeKind::Alias(Alias {
        name: node_range(state, pos, pos + 1),
        asname: None,
    });
    let node = add_node(state, kind, pos, pos + 1)?;
    matched(singleton_seq(node), pos + 1)
}

pub(super) fn parse_import_from_as_names(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_import_from_as_name(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = first_item(first.value, first.end);
    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::CommaImportFromAsName,
        start,
    )?;
    matched(sequence.items, sequence.end)
}

fn alias_after(state: &mut Parser, name: TextRange, pos: usize, after: usize) -> Step<NodeId> {
    if at(state, after, TokenKind::KwAs) && at(state, after + 1, TokenKind::Name) {
        let asname = Some(node_range(state, after + 1, after + 2));
        return finish(
            state,
            NodeKind::Alias(Alias { name, asname }),
            pos,
            after + 2,
        );
    }
    finish(
        state,
        NodeKind::Alias(Alias { name, asname: None }),
        pos,
        after,
    )
}

pub(super) fn parse_import_from_as_name(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    let name = node_range(state, pos, pos + 1);
    alias_after(state, name, pos, pos + 1)
}

pub(super) fn parse_dotted_as_names(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_dotted_as_name(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = first_item(first.value, first.end);
    let sequence = repeat_separated(source, state, budget, Separated::CommaDottedAsName, start)?;
    matched(sequence.items, sequence.end)
}

pub(super) fn parse_dotted_as_name(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_dotted_name(source, state, pos, budget)?;
    let Some(name) = found else {
        return no_match();
    };
    let range = node_text_range(state, name.value);
    alias_after(state, range, pos, name.end)
}

pub(super) fn parse_dotted_name(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    left_recursive(source, state, pos, budget, Memoized::DottedName)
}

pub(super) fn dotted_name_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = dotted_name_extend(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    dotted_name_first(state, pos)
}

fn dotted_name_extend(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_dotted_name(source, state, pos, budget)?;
    let Some(left) = found else {
        return no_match();
    };
    if !at(state, left.end, TokenKind::Dot) || !at(state, left.end + 1, TokenKind::Name) {
        return no_match();
    }
    dotted_name_node(state, pos, left.end + 2)
}

fn dotted_name_first(state: &mut Parser, pos: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    dotted_name_node(state, pos, pos + 1)
}

fn dotted_name_node(state: &mut Parser, pos: usize, end: usize) -> Step<NodeId> {
    let id = node_range(state, pos, end);
    let kind = NodeKind::Expr(Expr::Name {
        id,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, end)
}
