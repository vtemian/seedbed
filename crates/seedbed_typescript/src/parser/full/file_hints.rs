use super::file::{self, FirstElement, FirstPass};
use super::file_module;
use super::{Parser, Request, StageError, probe_incremental};
use crate::error::ParseError;
use crate::parser::rule::{DelimitedRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::trace::{Slot, Trace};

#[derive(Clone, Copy)]
pub struct Hints {
    pub dynamic: bool,
    pub import_meta: bool,
}

#[derive(Clone, Copy)]
pub(super) struct Batch<'a> {
    pub(super) kind: file::FileKind,
    pub(super) log: &'a Trace,
    pub(super) entries: &'a [FirstElement],
}

pub(super) fn empty() -> Hints {
    Hints {
        dynamic: false,
        import_meta: false,
    }
}

pub(super) fn merge(a: Hints, b: Hints) -> Hints {
    Hints {
        dynamic: a.dynamic || b.dynamic,
        import_meta: a.import_meta || b.import_meta,
    }
}

pub(super) fn defer(src: &[u8], mode: Mode, stop: usize) -> bool {
    match scan(src, stop, Goal::Normal, mode) {
        Ok(t) => matches!(t.kind, TokenKind::LeftParen | TokenKind::Less),
        Err(_) => false,
    }
}

fn imported(log: &Trace) -> bool {
    let mut i = 0;
    while i < log.checkpoint() {
        let Some(slot) = log.slot(i) else {
            return false;
        };
        if slot.imported {
            return true;
        }
        i += 1;
    }
    false
}

fn import_word(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwImport)
}

fn at_dot(previous: bool, kind: TokenKind, start: usize, offset: usize) -> bool {
    previous && kind == TokenKind::Dot && start == offset
}

fn import_dot(log: &Trace, range: Span, offset: usize) -> bool {
    let mut i = range.start;
    let mut previous = false;
    while i < range.stop {
        let Some(slot) = log.slot(i) else {
            return false;
        };
        let t = &slot.token;
        if at_dot(previous, t.kind, t.span.start, offset) {
            return true;
        }
        previous = import_word(t.kind);
        i += 1;
    }
    false
}

fn probe_type(
    src: &[u8],
    log: &Trace,
    range: Span,
    mut q: Request,
    mode: Mode,
) -> Result<bool, StageError> {
    q.context.type_probe = true;
    let mut local = Parser::empty(mode);
    let target = Rule::Delimited(DelimitedRule::TypeArguments);
    match probe_incremental(src, &mut local, q, target) {
        Ok(_) => Ok(imported(&local.log)),
        Err(StageError::Parse(ParseError::SyntaxError { offset })) => {
            Ok(import_dot(log, range, offset))
        }
        Err(StageError::Parse(ParseError::Miss | ParseError::Lexical(_))) => Ok(false),
        Err(
            e @ (StageError::Pending(_)
            | StageError::Parse(ParseError::Exhausted | ParseError::TooLarge)),
        ) => Err(e),
    }
}

fn probe(src: &[u8], pass: Batch<'_>, range: Span, q: Request) -> Result<bool, StageError> {
    let mode = pass.kind.mode();
    let Ok(t) = scan(src, q.pos, Goal::TypeDelimiter, mode) else {
        return Ok(false);
    };
    if t.kind != TokenKind::Less {
        return Ok(false);
    }
    probe_type(src, pass.log, range, q, mode)
}

fn at_left(
    src: &[u8],
    pass: Batch<'_>,
    entry: &FirstElement,
    depth: usize,
    slot: &Slot,
) -> Result<bool, StageError> {
    if !slot.left {
        return Ok(false);
    }
    let q = file::request(
        pass.kind,
        slot.token.span.stop,
        depth,
        entry.diagnostic.is_some(),
    );
    probe(src, pass, entry.tokens, q)
}

fn extra(
    src: &[u8],
    pass: Batch<'_>,
    entry: &FirstElement,
    depth: usize,
) -> Result<bool, StageError> {
    let mut i = entry.tokens.start;
    while i < entry.tokens.stop {
        let Some(slot) = pass.log.slot(i) else {
            return Ok(false);
        };
        match at_left(src, pass, entry, depth, slot) {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(false)
}

fn angle(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Less | TokenKind::LeftShift)
}

fn add_kind(found: (bool, bool), kind: TokenKind) -> (bool, bool) {
    (found.0 || import_word(kind), found.1 || angle(kind))
}

fn candidates(log: &Trace, range: Span) -> (bool, bool) {
    let mut i = range.start;
    let mut found = (false, false);
    while i < range.stop {
        let Some(slot) = log.slot(i) else {
            return found;
        };
        found = add_kind(found, slot.token.kind);
        i += 1;
    }
    found
}

fn hints(
    src: &[u8],
    pass: Batch<'_>,
    entry: &FirstElement,
    table: &file_module::Table,
    depth: usize,
) -> Result<Hints, StageError> {
    let (word, angle) = candidates(pass.log, entry.tokens);
    if !word {
        return Ok(empty());
    }
    let direct = table.hints(entry.item.id, pass.kind.mode());
    if direct.dynamic || !angle {
        return Ok(direct);
    }
    match extra(src, pass, entry, depth) {
        Ok(dynamic) => Ok(Hints { dynamic, ..direct }),
        Err(e) => Err(e),
    }
}

pub(super) fn fold(
    src: &[u8],
    pass: Batch<'_>,
    table: &file_module::Table,
    depth: usize,
) -> Result<Hints, StageError> {
    let mut acc = empty();
    let mut i = 0;
    while i < pass.entries.len() {
        let found = match hints(src, pass, &pass.entries[i], table, depth) {
            Ok(value) => value,
            Err(e) => return Err(e),
        };
        acc = merge(acc, found);
        i += 1;
    }
    Ok(acc)
}

pub fn source_hints(src: &[u8], pass: &FirstPass, depth: usize) -> Result<Hints, StageError> {
    let table = file_module::scan(src, &pass.state);
    let first = Batch {
        kind: pass.kind,
        log: &pass.state.log,
        entries: &pass.entries,
    };
    fold(src, first, &table, depth)
}

#[cfg(test)]
mod tests;
