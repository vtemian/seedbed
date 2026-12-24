use crate::scanner::name::replay_unit;
use crate::scanner::string::{
    StringQuote, Utf16Units, replay_string_unit, scan_string_literal, utf16,
};
use crate::scanner::template::{
    TemplateDelimiter, TemplateValue, replay_template_unit, scan_template_literal,
};
use crate::source::read_byte;
use crate::text::Span;

#[derive(Clone, Copy)]
pub enum Spelling {
    Raw,
    Scalar,
    Private,
    Identifier,
    Quoted,
    Template,
}

#[derive(Clone, Copy)]
enum Form {
    Scalar,
    Identifier,
    Quoted(StringQuote),
    Template,
}

#[derive(Clone, Copy)]
enum Piece {
    Empty,
    One(u32),
    Two(u32, u32),
    Raw(Span),
}

#[derive(Clone, Copy)]
pub struct Key {
    form: Form,
    pos: usize,
    stop: usize,
    pending: Piece,
}

fn initial(form: Form, pos: usize, stop: usize) -> Key {
    Key {
        form,
        pos,
        stop,
        pending: Piece::Empty,
    }
}

fn raw(bytes: Span) -> Key {
    Key {
        form: Form::Scalar,
        pos: 0,
        stop: 0,
        pending: Piece::Raw(bytes),
    }
}

fn valid_name(src: &[u8], mut pos: usize, stop: usize) -> bool {
    while pos < stop {
        let Some(unit) = replay_unit(src, pos, stop) else {
            return false;
        };
        if unit.next <= pos {
            return false;
        }
        pos = unit.next;
    }
    pos == stop
}

fn validated(src: &[u8], form: Form, pos: usize, stop: usize) -> Option<Key> {
    if valid_name(src, pos, stop) {
        Some(initial(form, pos, stop))
    } else {
        None
    }
}

fn same_span(a: Span, b: Span) -> bool {
    a.start == b.start && a.stop == b.stop
}

fn quoted(src: &[u8], s: Span) -> Option<Key> {
    let Ok(Some(value)) = scan_string_literal(src, s.start) else {
        return None;
    };
    if !same_span(value.span, s) {
        return None;
    }
    Some(initial(Form::Quoted(value.quote), s.start + 1, s.stop - 1))
}

fn continuation(src: &[u8], pos: usize) -> bool {
    match read_byte(src, pos) {
        Some(b) => b.value == b'}',
        None => false,
    }
}

fn width(delimiter: &TemplateDelimiter) -> usize {
    match delimiter {
        TemplateDelimiter::Backtick => 1,
        TemplateDelimiter::Substitution => 2,
    }
}

fn template(src: &[u8], s: Span) -> Option<Key> {
    let Ok(Some(value)) = scan_template_literal(src, s.start, continuation(src, s.start), true)
    else {
        return None;
    };
    if !same_span(value.span, s) {
        return None;
    }
    let delimiter = width(&value.delimiter);
    Some(initial(Form::Template, s.start + 1, s.stop - delimiter))
}

#[must_use]
pub fn read(src: &[u8], s: Span, spelling: Spelling) -> Option<Key> {
    match spelling {
        Spelling::Raw => Some(raw(s)),
        Spelling::Scalar => validated(src, Form::Scalar, s.start, s.stop),
        Spelling::Private => {
            if s.start >= s.stop {
                None
            } else {
                validated(src, Form::Scalar, s.start + 1, s.stop)
            }
        }
        Spelling::Identifier => validated(src, Form::Identifier, s.start, s.stop),
        Spelling::Quoted => quoted(src, s),
        Spelling::Template => template(src, s),
    }
}

fn piece(units: &Utf16Units) -> Piece {
    match units {
        Utf16Units::Empty => Piece::Empty,
        Utf16Units::Single(a) => Piece::One(*a),
        Utf16Units::Pair(a, b) => Piece::Two(*a, *b),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn refill(src: &[u8], form: Form, pos: usize, stop: usize) -> Option<(Piece, usize)> {
    match form {
        Form::Scalar => {
            let Some(u) = replay_unit(src, pos, stop) else {
                return None;
            };
            Some((Piece::One(u.value), u.next))
        }
        Form::Identifier => {
            let Some(u) = replay_unit(src, pos, stop) else {
                return None;
            };
            Some((piece(&utf16(u.value)), u.next))
        }
        Form::Quoted(quote) => {
            let Some(u) = replay_string_unit(src, pos, stop, quote) else {
                return None;
            };
            Some((piece(&u.units), u.next))
        }
        Form::Template => match replay_template_unit(src, pos, stop) {
            Some(TemplateValue::Decoded(u)) => Some((piece(&u.units), u.next)),
            Some(TemplateValue::Raw(span)) => Some((Piece::Raw(span), span.stop)),
            None => None,
        },
    }
}

fn pop(src: &[u8], pending: Piece) -> Option<(u32, Piece)> {
    match pending {
        Piece::Empty => None,
        Piece::One(a) => Some((a, Piece::Empty)),
        Piece::Two(a, b) => Some((a, Piece::One(b))),
        Piece::Raw(s) => {
            if s.start < s.stop
                && let Some(byte) = read_byte(src, s.start)
            {
                let tail = Span {
                    start: byte.next,
                    stop: s.stop,
                };
                return Some((u32::from(byte.value), Piece::Raw(tail)));
            }
            None
        }
    }
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn take(src: &[u8], mut key: Key) -> Option<(u32, Key)> {
    loop {
        if let Some((head, tail)) = pop(src, key.pending) {
            key.pending = tail;
            return Some((head, key));
        }
        if key.pos == key.stop {
            return None;
        }
        let Some((pending, next)) = refill(src, key.form, key.pos, key.stop) else {
            return None;
        };
        key.pos = next;
        key.pending = pending;
    }
}

fn same(a: &[u8], mut left: Key, b: &[u8], mut right: Key) -> bool {
    loop {
        let first = take(a, left);
        let second = take(b, right);
        let Some((u, xs)) = first else {
            return second.is_none();
        };
        let Some((v, ys)) = second else {
            return false;
        };
        if u != v {
            return false;
        }
        left = xs;
        right = ys;
    }
}

#[must_use]
pub fn matching(a: &[u8], left: Key, b: &[u8], right: Key) -> bool {
    same(a, left, b, right)
}

#[must_use]
pub fn equal(src: &[u8], left: Key, right: Key) -> bool {
    same(src, left, src, right)
}

#[must_use]
pub fn bytes(text: &[u8]) -> Key {
    raw(Span {
        start: 0,
        stop: text.len(),
    })
}

#[must_use]
pub fn word(src: &[u8], key: Key, expected: &[u8]) -> bool {
    same(src, key, expected, bytes(expected))
}

#[must_use]
pub fn present_equal(src: &[u8], left: Option<Key>, right: Option<Key>) -> bool {
    if let Some(a) = left
        && let Some(b) = right
    {
        equal(src, a, b)
    } else {
        false
    }
}

#[must_use]
pub fn spells(src: &[u8], span: Span, spelling: Spelling, expected: &[u8]) -> bool {
    if let Some(key) = read(src, span, spelling) {
        word(src, key, expected)
    } else {
        false
    }
}
