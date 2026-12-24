use crate::check::same_name;
use crate::source::read_byte;
use crate::text::Span;

#[derive(Clone, Copy)]
pub(super) struct Key {
    pub(super) first: Span,
    pub(super) second: Option<Span>,
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn separator(key: Key) -> Option<(u8, Key)> {
    let Some(span) = key.second else {
        return None;
    };
    Some((
        b':',
        Key {
            first: span,
            second: None,
        },
    ))
}

fn take(src: &[u8], key: Key) -> Option<(u8, Key)> {
    let first = key.first;
    if first.start < first.stop
        && let Some(byte) = read_byte(src, first.start)
    {
        let span = Span {
            start: byte.next,
            stop: first.stop,
        };
        return Some((
            byte.value,
            Key {
                first: span,
                second: key.second,
            },
        ));
    }
    separator(key)
}

fn stream(src: &[u8], mut left: Key, mut right: Key) -> bool {
    loop {
        let first = take(src, left);
        let second = take(src, right);
        let Some((x, next_left)) = first else {
            return second.is_none();
        };
        let Some((y, next_right)) = second else {
            return false;
        };
        if x != y {
            return false;
        }
        left = next_left;
        right = next_right;
    }
}

fn plain(src: &[u8], key: Key) -> bool {
    key.second.is_none() && key.first.start <= key.first.stop && key.first.stop <= src.len()
}

fn equal(src: &[u8], left: Key, right: Key) -> bool {
    if plain(src, left) && plain(src, right) {
        same_name(src, left.first, right.first)
    } else {
        stream(src, left, right)
    }
}

pub(super) fn contains(src: &[u8], seen: &[Key], key: Key) -> bool {
    let mut i = 0;
    while i < seen.len() {
        if equal(src, seen[i], key) {
            return true;
        }
        i += 1;
    }
    false
}
