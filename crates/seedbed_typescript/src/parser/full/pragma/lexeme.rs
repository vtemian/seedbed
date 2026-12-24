use crate::parser::full::file_text::{Glyph, drop_units, prefix, split, word};
use crate::scanner::space::is_white_space;
use crate::text::Span;

#[derive(Clone, Copy)]
pub(super) enum Name {
    Reference,
    Module,
    Dependency,
}

fn space(code: u32) -> bool {
    code != 0x85
        && code != 0x200b
        && (is_white_space(code) || matches!(code, 10 | 13 | 0x2028 | 0x2029))
}

fn skip(mut text: &[Glyph], spaces: bool) -> &[Glyph] {
    while let Some((head, tail)) = split(text) {
        if space(head.code) != spaces {
            break;
        }
        text = tail;
    }
    text
}

fn label(text: &[Glyph]) -> &[Glyph] {
    let tail = skip(text, false);
    &text[0..text.len() - tail.len()]
}

fn closed(mut text: &[Glyph]) -> bool {
    while let Some((_, tail)) = split(text) {
        if prefix(text, b"/>", false) {
            return true;
        }
        text = tail;
    }
    false
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn directive(text: &[Glyph]) -> Option<Name> {
    let slash = b'/';
    let marker = [slash, slash, slash];
    if !prefix(text, &marker, false) {
        return None;
    }
    let Some((left, body)) = split(skip(drop_units(text, 3), true)) else {
        return None;
    };
    if left.code != 60 {
        return None;
    }
    let key = label(body);
    if key.len() == body.len() || !closed(drop_units(body, key.len() + 1)) {
        return None;
    }
    if word(key, b"reference", true) {
        Some(Name::Reference)
    } else if word(key, b"amd-module", true) {
        Some(Name::Module)
    } else if word(key, b"amd-dependency", true) {
        Some(Name::Dependency)
    } else {
        None
    }
}

fn quoted(mut value: &[Glyph], quote: Glyph) -> Option<Span> {
    while let Some((head, tail)) = split(value) {
        if head.code == quote.code {
            return Some(Span {
                start: quote.start + 1,
                stop: head.start,
            });
        }
        value = tail;
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn argument_at(text: &[Glyph], key: &[u8]) -> Option<Span> {
    if !prefix(text, key, true) {
        return None;
    }
    let Some((equal, after)) = split(skip(drop_units(text, key.len()), true)) else {
        return None;
    };
    if equal.code != 61 {
        return None;
    }
    let Some((quote, value)) = split(skip(after, true)) else {
        return None;
    };
    if quote.code == 34 || quote.code == 39 {
        quoted(value, quote)
    } else {
        None
    }
}

fn find(mut text: &[Glyph], key: &[u8]) -> Option<Span> {
    while let Some((head, tail)) = split(text) {
        if space(head.code) {
            let item = argument_at(tail, key);
            if item.is_some() {
                return item;
            }
        }
        text = tail;
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn argument(text: &[Glyph], range: Span, key: &[u8]) -> Option<Span> {
    let Some(span) = find(text, key) else {
        return None;
    };
    if range.start < span.start && span.start <= span.stop && span.stop < range.stop {
        Some(span)
    } else {
        None
    }
}
