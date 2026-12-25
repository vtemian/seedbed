use super::context::{Context, Found, expect};
use super::log::{Fault, Log, missing, note};
use super::property::class_escape;
use super::ranges::reversed;
use super::set_character::{set_character, string_disjunction};
use super::view::{BEYOND, View, ahead, code, size};
use alloc::vec::Vec;

#[derive(Clone, Copy)]
struct Operand {
    character: Option<u32>,
    strings: bool,
    next: usize,
}

#[derive(Clone, Copy)]
enum Wait {
    First,
    Chain {
        op: u32,
        pos: usize,
        strings: bool,
    },
    Right {
        start: usize,
        left: Operand,
        strings: bool,
    },
    Item {
        start: usize,
        strings: bool,
    },
}

#[derive(Clone, Copy)]
struct Class {
    invert: bool,
    start: usize,
}

#[derive(Clone, Copy)]
struct Frame {
    class: Class,
    wait: Wait,
}

enum Action {
    Ask(Frame, usize),
    Give(Operand),
}

struct Stack {
    slots: Vec<Frame>,
    live: usize,
}

fn push(stack: &mut Stack, frame: Frame) {
    if stack.live < stack.slots.len() {
        stack.slots[stack.live] = frame;
    } else {
        stack.slots.push(frame);
    }
    stack.live += 1;
}

fn pop(stack: &mut Stack) -> Option<Frame> {
    if stack.live == 0 {
        return None;
    }
    stack.live -= 1;
    Some(stack.slots[stack.live])
}

fn class_end(v: &View, pos: usize) -> bool {
    pos >= size(v) || code(v, pos) == 93
}

fn set_operator(v: &View, pos: usize) -> bool {
    let found = code(v, pos);
    matches!(found, 38 | 45) && ahead(v, pos, 1) == found
}

fn class_value(found: &Found) -> Operand {
    Operand {
        character: None,
        strings: found.value,
        next: found.next,
    }
}

fn leaf(ctx: &Context, pos: usize, log: &mut Log) -> Operand {
    let v = &ctx.input;
    if code(v, pos) == 92 {
        if let Some(found) = class_escape(ctx, pos, log) {
            return class_value(&found);
        }
        if ahead(v, pos, 1) == 113 {
            return class_value(&string_disjunction(ctx, pos, log));
        }
    }
    let found = set_character(ctx, pos, log);
    Operand {
        character: Some(found.value),
        strings: false,
        next: found.next,
    }
}

fn close(ctx: &Context, class: Class, strings: bool, pos: usize, log: &mut Log) -> Action {
    let next = expect(&ctx.input, 93, pos, log);
    Action::Give(Operand {
        character: None,
        strings: !class.invert && strings,
        next,
    })
}

fn separator(v: &View, op: u32, pos: usize, log: &mut Log) -> usize {
    let found = code(v, pos);
    if !matches!(found, 38 | 45) {
        missing(log, v, pos);
        return pos;
    }
    if ahead(v, pos, 1) != found {
        let fault = if found == 38 {
            Fault::Unexpected
        } else {
            Fault::MixedOperators
        };
        note(log, v, fault, pos, pos + 1);
        return pos + 1;
    }
    if found != op {
        note(log, v, Fault::MixedOperators, pos, pos + 2);
    }
    if found == 38 && ahead(v, pos, 2) == 38 {
        note(log, v, Fault::Unexpected, pos + 2, pos + 3);
        return pos + 3;
    }
    pos + 2
}

fn finish_chain(ctx: &Context, class: Class, op: u32, found: Found, log: &mut Log) -> Action {
    if op != 45 && class.invert && found.value {
        note(
            log,
            &ctx.input,
            Fault::StringComplement,
            class.start,
            found.next,
        );
    }
    close(ctx, class, found.value, found.next, log)
}

fn chain(ctx: &Context, class: Class, op: u32, found: Found, log: &mut Log) -> Action {
    let v = &ctx.input;
    if class_end(v, found.next) {
        return finish_chain(ctx, class, op, found, log);
    }
    let next = separator(v, op, found.next, log);
    if class_end(v, next) {
        note(log, v, Fault::SetOperand, next, next);
        let done = Found {
            value: found.value,
            next,
        };
        return finish_chain(ctx, class, op, done, log);
    }
    let wait = Wait::Chain {
        op,
        pos: found.next,
        strings: found.value,
    };
    Action::Ask(Frame { class, wait }, next)
}

fn complement(ctx: &Context, class: Class, start: usize, found: &Operand, log: &mut Log) {
    if class.invert && found.strings {
        note(log, &ctx.input, Fault::StringComplement, start, found.next);
    }
}

fn after(start: usize, next: usize) -> usize {
    if next > start { next } else { start + 1 }
}

#[derive(Clone, Copy)]
struct Item {
    start: usize,
    left: Operand,
    strings: bool,
}

enum Union {
    Next(Item),
    Done(Action),
}

fn follow(ctx: &Context, class: Class, start: usize, found: Found, log: &mut Log) -> Union {
    let v = &ctx.input;
    let pos = after(start, found.next);
    if class_end(v, pos) {
        return Union::Done(close(ctx, class, found.value, pos, log));
    }
    if set_operator(v, pos) {
        note(log, v, Fault::MixedOperators, pos, pos + 2);
        let left = Operand {
            character: Some(BEYOND),
            strings: false,
            next: pos + 2,
        };
        return Union::Next(Item {
            start: pos,
            left,
            strings: found.value,
        });
    }
    let wait = Wait::Item {
        start: pos,
        strings: found.value,
    };
    Union::Done(Action::Ask(Frame { class, wait }, pos))
}

fn joined(ctx: &Context, pos: usize, log: &mut Log) -> usize {
    let v = &ctx.input;
    if set_operator(v, pos) {
        note(log, v, Fault::MixedOperators, pos, pos + 2);
        return pos + 2;
    }
    if code(v, pos) == 38 {
        note(log, v, Fault::Unexpected, pos, pos + 1);
        return pos + 1;
    }
    if code(v, pos) == 45 { pos + 1 } else { pos }
}

fn ranged(v: &View, pos: usize) -> bool {
    code(v, pos) == 45 && ahead(v, pos, 1) != 45 && !class_end(v, pos + 1)
}

fn union_step(ctx: &Context, class: Class, item: Item, log: &mut Log) -> Union {
    let v = &ctx.input;
    if item.start >= size(v) {
        return Union::Done(close(ctx, class, item.strings, item.start, log));
    }
    let pos = item.left.next;
    if ranged(v, pos) {
        let wait = Wait::Right {
            start: item.start,
            left: item.left,
            strings: item.strings,
        };
        return Union::Done(Action::Ask(Frame { class, wait }, pos + 1));
    }
    let found = Found {
        value: item.strings,
        next: joined(ctx, pos, log),
    };
    follow(ctx, class, item.start, found, log)
}

fn union(ctx: &Context, class: Class, first: Union, log: &mut Log) -> Action {
    let mut state = first;
    loop {
        match state {
            Union::Next(item) => state = union_step(ctx, class, item, log),
            Union::Done(action) => return action,
        }
    }
}

fn after_first(ctx: &Context, class: Class, first: Operand, log: &mut Log) -> Action {
    let v = &ctx.input;
    let op = code(v, first.next);
    if set_operator(v, first.next) {
        if op == 45 {
            complement(ctx, class, class.start, &first, log);
        }
        let found = Found {
            value: first.strings,
            next: first.next,
        };
        return chain(ctx, class, op, found, log);
    }
    let ordinary = !matches!(op, 38 | 45);
    if ordinary {
        complement(ctx, class, class.start, &first, log);
    }
    let item = Item {
        start: class.start,
        left: first,
        strings: ordinary && first.strings,
    };
    union(ctx, class, Union::Next(item), log)
}

fn open(ctx: &Context, pos: usize, log: &mut Log) -> Action {
    let v = &ctx.input;
    let invert = ahead(v, pos, 1) == 94;
    let start = if invert { pos + 2 } else { pos + 1 };
    let class = Class { invert, start };
    if class_end(v, start) {
        return close(ctx, class, false, start, log);
    }
    if set_operator(v, start) {
        note(log, v, Fault::SetOperand, start, start);
        let first = Operand {
            character: None,
            strings: false,
            next: start,
        };
        return after_first(ctx, class, first, log);
    }
    let wait = Wait::First;
    Action::Ask(Frame { class, wait }, start)
}

fn range_end(ctx: &Context, class: Class, item: &Item, right: &Operand, log: &mut Log) {
    let v = &ctx.input;
    let second = item.left.next + 1;
    complement(ctx, class, second, right, log);
    if right.character.is_none() {
        note(log, v, Fault::Endpoint, second, right.next);
    } else if reversed(item.left.character, right.character) {
        note(log, v, Fault::ReversedRange, item.start, right.next);
    }
}

fn resume(ctx: &Context, frame: Frame, found: Operand, log: &mut Log) -> Action {
    let class = frame.class;
    match frame.wait {
        Wait::First => after_first(ctx, class, found, log),
        Wait::Chain { op, pos, strings } => {
            let rest = Found {
                value: strings && (op == 45 || found.strings),
                next: after(pos, found.next),
            };
            chain(ctx, class, op, rest, log)
        }
        Wait::Right {
            start,
            left,
            strings,
        } => {
            let item = Item {
                start,
                left,
                strings,
            };
            range_end(ctx, class, &item, &found, log);
            let rest = Found {
                value: strings || found.strings,
                next: found.next,
            };
            let first = follow(ctx, class, start, rest, log);
            union(ctx, class, first, log)
        }
        Wait::Item { start, strings } => {
            let item = Item {
                start,
                left: found,
                strings,
            };
            union(ctx, class, Union::Next(item), log)
        }
    }
}

fn ask(ctx: &Context, pos: usize, log: &mut Log) -> Action {
    if code(&ctx.input, pos) == 91 {
        return open(ctx, pos, log);
    }
    Action::Give(leaf(ctx, pos, log))
}

fn low_end(ctx: &Context, frame: &Frame, log: &mut Log) {
    match frame.wait {
        Wait::Right { start, left, .. } => {
            if left.character.is_none() {
                note(log, &ctx.input, Fault::Endpoint, start, left.next);
            }
        }
        Wait::First | Wait::Chain { .. } | Wait::Item { .. } => {}
    }
}

pub(super) fn class_set(ctx: &Context, start: usize, log: &mut Log) -> usize {
    let mut stack = Stack {
        slots: Vec::new(),
        live: 0,
    };
    let mut action = open(ctx, start, log);
    loop {
        match action {
            Action::Ask(frame, pos) => {
                low_end(ctx, &frame, log);
                push(&mut stack, frame);
                action = ask(ctx, pos, log);
            }
            Action::Give(found) => match pop(&mut stack) {
                Some(frame) => action = resume(ctx, frame, found, log),
                None => return found.next,
            },
        }
    }
}
