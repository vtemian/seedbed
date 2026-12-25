use super::context::{Context, Found, sets, source_point, wide};
use super::escape::character_escape;
use super::groups::{
    Groups, branch, decimal_reference, leave, named_reference, no_groups, open_count, open_group,
    resolve,
};
use super::log::{Fault, Log, missing, note};
use super::property::class_escape;
use super::quantifier::quantifier;
use super::ranges::class_ranges;
use super::set::class_set;
use super::view::{ahead, code, size};

fn atom(next: usize) -> Found {
    Found { value: true, next }
}

fn boundary(next: usize) -> Found {
    Found { value: false, next }
}

fn escape(ctx: &Context, g: &mut Groups, pos: usize, log: &mut Log) -> Found {
    let v = &ctx.input;
    let found = ahead(v, pos, 1);
    if matches!(found, 66 | 98) {
        return boundary(pos + 2);
    }
    if found == 107 {
        return atom(named_reference(ctx, g, pos, log));
    }
    if found == 113 && sets(ctx.mode) {
        note(log, v, Fault::StringAtom, pos, pos + 2);
        return atom(pos + 2);
    }
    if let Some(class) = class_escape(ctx, pos, log) {
        return atom(class.next);
    }
    if matches!(found, 49..=57) {
        return atom(decimal_reference(v, g, pos));
    }
    atom(character_escape(ctx, pos, true, log).next)
}

fn close(ctx: &Context, g: &mut Groups, pos: usize, log: &mut Log) -> Found {
    if let Some(value) = leave(g) {
        return Found {
            value,
            next: pos + 1,
        };
    }
    note(log, &ctx.input, Fault::Unexpected, pos, pos + 1);
    atom(pos + 1)
}

fn stray(ctx: &Context, pos: usize, log: &mut Log) -> Found {
    if wide(ctx.mode) {
        note(log, &ctx.input, Fault::Unexpected, pos, pos + 1);
    }
    atom(pos + 1)
}

fn class(ctx: &Context, pos: usize, log: &mut Log) -> Found {
    if sets(ctx.mode) {
        return atom(class_set(ctx, pos, log));
    }
    atom(class_ranges(ctx, pos, log))
}

fn term(ctx: &Context, g: &mut Groups, state: &Found, log: &mut Log) -> Found {
    let pos = state.next;
    match code(&ctx.input, pos) {
        124 => {
            branch(g);
            boundary(pos + 1)
        }
        36 | 94 => boundary(pos + 1),
        92 => escape(ctx, g, pos, log),
        40 => boundary(open_group(ctx, g, pos, log)),
        41 => close(ctx, g, pos, log),
        42 | 43 | 63 | 123 => quantifier(ctx, pos, state.value, log),
        91 => class(ctx, pos, log),
        93 | 125 => stray(ctx, pos, log),
        _ => atom(source_point(ctx, pos).next),
    }
}

fn clamp(pos: usize, next: usize, limit: usize) -> usize {
    if next <= pos {
        return pos + 1;
    }
    if next > limit { limit } else { next }
}

fn disjunction(ctx: &Context, g: &mut Groups, log: &mut Log) {
    let limit = size(&ctx.input);
    let mut state = Found {
        value: false,
        next: 0,
    };
    while state.next < limit {
        let found = term(ctx, g, &state, log);
        state = Found {
            value: found.value,
            next: clamp(state.next, found.next, limit),
        };
    }
}

fn unclosed(ctx: &Context, count: usize, log: &mut Log) {
    let mut left = count;
    while left > 0 {
        missing(log, &ctx.input, size(&ctx.input));
        left -= 1;
    }
}

pub(super) fn pattern(ctx: &Context, log: &mut Log) {
    let mut groups = no_groups();
    disjunction(ctx, &mut groups, log);
    unclosed(ctx, open_count(&groups), log);
    resolve(&ctx.input, &groups, log);
}
