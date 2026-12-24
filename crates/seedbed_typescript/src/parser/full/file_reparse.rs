use alloc::vec::Vec;

use super::file::{self, FileKind, FirstElement, FirstPass};
use super::file_cursor::{self, Cursor};
use super::{Items, NodeId, Parsed, Parser, StageError, file_module, file_trace};
use crate::error::ParseError;
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use crate::trace::Trace;

pub struct Selected {
    pub kind: FileKind,
    pub state: Parser,
    pub statements: Items,
    pub eof: Span,
    pub first: Vec<FirstElement>,
    prior: Option<(Trace, Option<bool>)>,
}

impl Selected {
    #[must_use]
    pub fn reparsed(&self) -> bool {
        self.prior.is_some()
    }

    #[must_use]
    pub fn first_replaced(&self) -> Option<bool> {
        match &self.prior {
            None => None,
            Some((_, first)) => *first,
        }
    }

    #[must_use]
    pub fn first_trace(&self) -> &Trace {
        match &self.prior {
            None => &self.state.log,
            Some((log, _)) => log,
        }
    }
}

struct Plan {
    kind: FileKind,
    depth: usize,
    entries: Vec<FirstElement>,
    candidates: Vec<bool>,
    original: Trace,
}

impl Plan {
    fn first_candidate(&self) -> Option<bool> {
        if self.candidates.is_empty() {
            None
        } else {
            Some(self.candidates[0])
        }
    }
}

#[derive(Clone, Copy)]
struct Point {
    pos: usize,
    cursor: Cursor,
}

enum Step {
    SelectedStatement(NodeId, Point),
    Eof(Span),
}

fn keep(plan: &Plan, state: &mut Parser, i: usize, offset: usize) -> Result<Parsed, StageError> {
    let entry = plan.entries[i];
    if let Some(why) = entry.diagnostic {
        return Err(StageError::Parse(file::at_token(why, offset)));
    }
    match file_trace::append(&plan.original, &mut state.log, entry.tokens) {
        Ok(()) => Ok(entry.item),
        Err(e) => Err(StageError::Parse(e)),
    }
}

fn pick(
    src: &[u8],
    plan: &Plan,
    state: &mut Parser,
    point: Point,
    offset: usize,
) -> Result<Parsed, StageError> {
    match point.cursor {
        Cursor::Done => Err(StageError::Parse(ParseError::SyntaxError { offset })),
        Cursor::Retain(i) => keep(plan, state, i, offset),
        Cursor::Reparse(_) => {
            let q = file::request(plan.kind, point.pos, plan.depth, true);
            match file::element(src, state, q) {
                Ok(item) => Ok(item),
                Err(StageError::Parse(why)) => Err(StageError::Parse(file::at_token(why, offset))),
                Err(StageError::Pending(target)) => Err(StageError::Pending(target)),
            }
        }
    }
}

fn advance(src: &[u8], plan: &Plan, state: &mut Parser, point: Point) -> Result<Step, StageError> {
    let head = match scan(src, point.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(StageError::Parse(ParseError::Lexical(e))),
    };
    let span = head.span;
    if head.kind == TokenKind::Eof {
        return match state.log.push(head) {
            Ok(()) => Ok(Step::Eof(span)),
            Err(e) => Err(StageError::Parse(e)),
        };
    }
    let item = pick(src, plan, state, point, span.start)?;
    let pos = item.span.stop;
    let cursor = file_cursor::advance(&plan.entries, &plan.candidates, point.cursor, pos);
    Ok(Step::SelectedStatement(item.id, Point { pos, cursor }))
}

fn statements(values: Vec<NodeId>, stop: usize) -> Items {
    Items {
        span: Span { start: 0, stop },
        values,
        trailing_comma: false,
    }
}

fn replay(
    source_bytes: &[u8],
    plan: &Plan,
    state: &mut Parser,
) -> Result<(Items, Span), StageError> {
    let cursor = file_cursor::begin(&plan.candidates, 0);
    let mut point = Point { pos: 0, cursor };
    let mut values = Vec::new();
    loop {
        match advance(source_bytes, plan, state, point) {
            Err(why) => return Err(why),
            Ok(Step::SelectedStatement(id, next)) => {
                values.push(id);
                point = next;
            }
            Ok(Step::Eof(eof)) => return Ok((statements(values, point.pos), eof)),
        }
    }
}

fn rebuild(src: &[u8], plan: Plan, mut state: Parser) -> Result<Selected, StageError> {
    let (statements, eof) = replay(src, &plan, &mut state)?;
    let replaced = plan.first_candidate();
    Ok(Selected {
        kind: plan.kind,
        state,
        statements,
        eof,
        first: plan.entries,
        prior: Some((plan.original, replaced)),
    })
}

fn original_items(src: &[u8], first: &FirstPass) -> Result<Items, StageError> {
    let mut values = Vec::new();
    let mut i = 0;
    loop {
        if i == first.entries.len() {
            return Ok(statements(values, first.stop));
        }
        let entry = first.entries[i];
        if let Some(reason) = entry.diagnostic {
            let failure = match scan(src, entry.start, Goal::Normal, first.state.mode) {
                Ok(t) => file::at_token(reason, t.span.start),
                Err(e) => ParseError::Lexical(e),
            };
            return Err(StageError::Parse(failure));
        }
        values.push(entry.item.id);
        i += 1;
    }
}

fn retain(src: &[u8], first: FirstPass) -> Result<Selected, StageError> {
    let statements = original_items(src, &first)?;
    Ok(Selected {
        kind: first.kind,
        state: first.state,
        statements,
        eof: first.eof,
        first: first.entries,
        prior: None,
    })
}

fn needs_reparse(kind: FileKind, indicator: Option<NodeId>, possible: bool) -> bool {
    !kind.ambient() && indicator.is_some() && possible
}

fn select(src: &[u8], mut first: FirstPass, depth: usize) -> Result<Selected, StageError> {
    let decision = file_module::select(src, &first.state, &first.entries);
    if !needs_reparse(first.kind, decision.indicator, decision.possible) {
        return retain(src, first);
    }
    let plan = Plan {
        kind: first.kind,
        depth,
        entries: first.entries,
        candidates: decision.candidates,
        original: core::mem::replace(&mut first.state.log, Trace::empty()),
    };
    rebuild(src, plan, first.state)
}

pub fn read_selected(src: &[u8], kind: FileKind, depth: usize) -> Result<Selected, StageError> {
    match file::first_pass(src, kind, depth) {
        Err(why) => Err(why),
        Ok(first) => select(src, first, depth),
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/file_reparse_tests.rs"]
mod tests;
