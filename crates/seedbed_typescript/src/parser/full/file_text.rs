use alloc::vec::Vec;

use crate::scanner::utf8::scan_utf8_sequence;
use crate::text::Span;

#[derive(Clone, Copy)]
pub(super) struct Glyph {
    pub(super) code: u32,
    pub(super) start: usize,
}

fn normal(code: u32, path: bool) -> u32 {
    if path && code == 92 { 47 } else { code }
}

fn decode(bytes: &[u8], offset: usize, path: bool) -> Vec<Glyph> {
    let mut out = Vec::new();
    let mut pos = 0;
    while let Some((code, width)) = scan_utf8_sequence(bytes, pos) {
        out.push(Glyph {
            code: normal(code, path),
            start: offset + pos,
        });
        pos += width;
    }
    out
}

pub(super) fn units(src: &[u8], range: Span, path: bool) -> Vec<Glyph> {
    decode(&src[range.start..range.stop], range.start, path)
}

pub(super) fn split(xs: &[Glyph]) -> Option<(Glyph, &[Glyph])> {
    if xs.is_empty() {
        None
    } else {
        Some((xs[0], &xs[1..xs.len()]))
    }
}

pub(super) fn drop_units(xs: &[Glyph], count: usize) -> &[Glyph] {
    if count > xs.len() {
        &xs[xs.len()..xs.len()]
    } else {
        &xs[count..xs.len()]
    }
}

fn lower(value: u32, insensitive: bool) -> u32 {
    if insensitive && matches!(value, 65..=90) {
        value + 32
    } else {
        value
    }
}

pub(super) fn word(xs: &[Glyph], key: &[u8], insensitive: bool) -> bool {
    if xs.len() != key.len() {
        return false;
    }
    let mut i = 0;
    while i < key.len() {
        if lower(xs[i].code, insensitive) != lower(u32::from(key[i]), insensitive) {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn prefix(xs: &[Glyph], key: &[u8], insensitive: bool) -> bool {
    if xs.len() < key.len() {
        return false;
    }
    word(&xs[0..key.len()], key, insensitive)
}
