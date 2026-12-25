use super::log::{Log, missing};
use super::view::{Point, View, code, point};

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Legacy,
    Unicode,
    Sets,
}

pub(super) fn wide(mode: Mode) -> bool {
    match mode {
        Mode::Legacy => false,
        Mode::Unicode | Mode::Sets => true,
    }
}

pub(super) fn sets(mode: Mode) -> bool {
    match mode {
        Mode::Legacy | Mode::Unicode => false,
        Mode::Sets => true,
    }
}

pub(super) struct Context {
    pub(super) input: View,
    pub(super) mode: Mode,
    pub(super) named: bool,
}

#[derive(Clone, Copy)]
pub(super) struct Found {
    pub(super) value: bool,
    pub(super) next: usize,
}

pub(super) fn digit(code: u32) -> bool {
    matches!(code, 48..=57)
}

pub(super) fn expect(v: &View, wanted: u32, pos: usize, log: &mut Log) -> usize {
    if code(v, pos) == wanted {
        return pos + 1;
    }
    missing(log, v, pos);
    pos
}

pub(super) fn source_point(ctx: &Context, pos: usize) -> Point {
    if wide(ctx.mode) {
        return point(&ctx.input, pos);
    }
    Point {
        value: code(&ctx.input, pos),
        next: pos + 1,
    }
}
