use alloc::boxed::Box;
use alloc::vec::Vec;

use super::Reply;
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{ClassMemberFlags, Context, JsxEntry, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::token::Mode;

const LEVELS: usize = 26;
const ROOM: usize = 52;
const SPREAD: usize = 8192;
const WAYS: usize = 8;
const STRIDE: usize = 1031;

#[derive(Clone, Copy)]
enum Guess {
    Arrow,
    Method,
    Mapped,
    Arguments,
}

#[derive(Clone, Copy)]
struct Missed {
    guess: Guess,
    mode: Mode,
    pos: usize,
    context: Context,
}

#[derive(Clone, Copy)]
pub(super) struct Attempt {
    missed: Missed,
    nodes: usize,
}

#[derive(Clone)]
enum Slot {
    Empty,
    Saved(Box<Missed>),
}

pub(super) struct Memory {
    limit: Option<usize>,
    size: usize,
    rows: Vec<Slot>,
}

fn guess(rule: Rule) -> Option<Guess> {
    match rule {
        Rule::Node(NodeRule::ArrowFunction) => Some(Guess::Arrow),
        Rule::Node(NodeRule::MethodDeclaration) => Some(Guess::Method),
        Rule::Node(NodeRule::MappedType) => Some(Guess::Mapped),
        Rule::Delimited(DelimitedRule::TypeArgumentsInExpression) => Some(Guess::Arguments),
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Terminator(_)
        | Rule::Access(_)
        | Rule::Chain(_) => None,
    }
}

fn code(guess: Guess) -> usize {
    match guess {
        Guess::Arrow => 0,
        Guess::Method => 1,
        Guess::Mapped => 2,
        Guess::Arguments => 3,
    }
}

fn is_tsx(mode: Mode) -> bool {
    matches!(mode, Mode::Tsx)
}

fn plain(context: &Context) -> bool {
    matches!(context.jsx_entry, JsxEntry::Expression) && context.declaration_export.is_none()
}

fn same_member(a: Option<ClassMemberFlags>, b: Option<ClassMemberFlags>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            x.is_async == y.is_async && x.declared == y.declared && x.accessor == y.accessor
        }
        (None, Some(_)) | (Some(_), None) => false,
    }
}

fn same_scope(a: &Context, b: &Context) -> bool {
    a.ambient == b.ambient
        && a.allow_in == b.allow_in
        && a.yield_context == b.yield_context
        && a.await_context == b.await_context
        && a.parameter_outer_await == b.parameter_outer_await
        && a.allow_arrow_return == b.allow_arrow_return
        && a.decorator == b.decorator
        && a.allow_conditional_type == b.allow_conditional_type
}

fn same_context(a: &Context, b: &Context) -> bool {
    same_scope(a, b)
        && a.in_with_statement == b.in_with_statement
        && a.type_probe == b.type_probe
        && a.in_jsdoc == b.in_jsdoc
        && a.permit_const_modifier == b.permit_const_modifier
        && a.stop_at_static_block == b.stop_at_static_block
        && a.async_modifier == b.async_modifier
        && same_member(a.class_member, b.class_member)
}

fn same(a: &Missed, b: &Missed) -> bool {
    a.pos == b.pos
        && code(a.guess) == code(b.guess)
        && is_tsx(a.mode) == is_tsx(b.mode)
        && same_context(&a.context, &b.context)
}

fn flags(context: &Context) -> usize {
    let mut bits = 0;
    if context.await_context {
        bits += 4;
    }
    if context.parameter_outer_await {
        bits += 8;
    }
    if context.type_probe {
        bits += 16;
    }
    if context.allow_arrow_return {
        bits += 32;
    }
    bits
}

fn index(missed: &Missed) -> usize {
    missed.pos % SPREAD * WAYS + (flags(&missed.context) + code(missed.guess)) * STRIDE
}

fn size(length: usize) -> usize {
    if length < SPREAD {
        return (length + 1) * WAYS;
    }
    SPREAD * WAYS
}

fn blank(rows: usize) -> Vec<Slot> {
    alloc::vec![Slot::Empty; rows]
}

#[must_use]
pub fn sufficient_depth(length: usize) -> Option<usize> {
    if length < usize::MAX / ROOM {
        return Some((length + 1) * ROOM);
    }
    None
}

fn ample(length: usize) -> Option<usize> {
    if length < usize::MAX / LEVELS {
        return Some((length + 1) * LEVELS);
    }
    None
}

impl Memory {
    pub(super) fn new(length: usize) -> Self {
        Self {
            limit: ample(length),
            size: size(length),
            rows: Vec::new(),
        }
    }

    pub(super) fn attempt(
        &self,
        src: Input<'_, '_>,
        state: &Parser,
        rule: Rule,
        q: Request,
    ) -> Option<Box<Attempt>> {
        if let Some(guess) = guess(rule)
            && let Some(limit) = self.limit
            && src.entry.is_none()
            && limit <= q.depth
            && q.pos <= src.src.len()
            && plain(&q.context)
        {
            return Some(Box::new(Attempt {
                missed: Missed {
                    guess,
                    mode: state.mode,
                    pos: q.pos,
                    context: q.context,
                },
                nodes: state.node_count(),
            }));
        }
        None
    }

    pub(super) fn knows(&self, attempt: &Attempt) -> bool {
        if self.rows.is_empty() {
            return false;
        }
        if let Slot::Saved(old) = &self.rows[index(&attempt.missed) % self.rows.len()] {
            return same(old, &attempt.missed);
        }
        false
    }

    fn insert(&mut self, missed: Missed) {
        if self.rows.is_empty() {
            self.rows = blank(self.size);
        }
        if !self.rows.is_empty() {
            let i = index(&missed) % self.rows.len();
            self.rows[i] = Slot::Saved(Box::new(missed));
        }
    }

    pub(super) fn settle(&mut self, attempt: Option<Box<Attempt>>, nodes: usize, reply: &Reply) {
        if let Some(attempt) = attempt
            && attempt.nodes < nodes
            && matches!(reply, Err(StageError::Parse(ParseError::Miss)))
        {
            self.insert(attempt.missed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Attempt, Box, Context, Guess, Memory, Missed, Mode, ParseError, Slot, StageError};

    #[test]
    fn only_a_miss_that_added_nodes_fills_a_cache_slot() {
        let mut memory = Memory::new(13);
        let attempt = Attempt {
            missed: Missed {
                guess: Guess::Arrow,
                mode: Mode::Tsx,
                pos: 5,
                context: Context::root(),
            },
            nodes: 4,
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        memory.settle(Some(Box::new(attempt)), 4, &miss);
        assert!(memory.rows.is_empty());
        memory.settle(Some(Box::new(attempt)), 5, &miss);
        assert_eq!(memory.rows.len(), memory.size);
        assert_eq!(
            memory
                .rows
                .iter()
                .filter(|s| matches!(s, Slot::Saved(_)))
                .count(),
            1
        );
        assert!(memory.knows(&attempt));
        let mut other = attempt;
        other.missed.mode = Mode::Ts;
        assert!(!memory.knows(&other));
        memory.settle(Some(Box::new(other)), 5, &miss);
        assert!(!memory.knows(&attempt));
        assert!(memory.knows(&other));
    }
}
