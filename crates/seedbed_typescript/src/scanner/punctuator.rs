use super::match_byte;
use super::punctuators::{Entry, tails};
use super::run::digit;
use crate::source::{ByteStep, read_byte};
use crate::token::{Goal, Mode, TokenKind};

type Hit = (TokenKind, usize);

fn permitted(bytes: &[u8], stop: usize, mode: Mode, kind: TokenKind) -> bool {
    if kind == TokenKind::QuestionDot {
        return match read_byte(bytes, stop) {
            Some(following) => !digit(following.value),
            None => true,
        };
    }
    if kind == TokenKind::LessSlash {
        return matches!(mode, Mode::Tsx) && match_byte(bytes, stop, b'*').is_none();
    }
    true
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn match_tail(bytes: &[u8], next: usize, entry: Entry) -> Option<usize> {
    if entry.1 == 0 {
        return Some(next);
    }
    let Some(a) = match_byte(bytes, next, entry.1) else {
        return None;
    };
    if entry.2 == 0 {
        return Some(a);
    }
    let Some(b) = match_byte(bytes, a, entry.2) else {
        return None;
    };
    if entry.3 == 0 {
        return Some(b);
    }
    match_byte(bytes, b, entry.3)
}

fn candidate(bytes: &[u8], next: usize, mode: Mode, entry: Entry) -> Option<Hit> {
    match match_tail(bytes, next, entry) {
        Some(stop) if permitted(bytes, stop, mode, entry.0) => Some((entry.0, stop)),
        Some(_) | None => None,
    }
}

fn select(bytes: &[u8], next: usize, mode: Mode, entries: &[Entry]) -> Option<Hit> {
    let mut i = 0;
    while i < entries.len() {
        if let Some(hit) = candidate(bytes, next, mode, entries[i]) {
            return Some(hit);
        }
        i += 1;
    }
    None
}

#[must_use]
pub fn scan_punctuator(bytes: &[u8], pos: usize, mode: Mode) -> Option<Hit> {
    match read_byte(bytes, pos) {
        Some(first) => select(bytes, first.next, mode, tails(first.value)),
        None => None,
    }
}

#[must_use]
pub fn scan_optional_chain_punctuator(bytes: &[u8], pos: usize) -> Option<usize> {
    match scan_punctuator(bytes, pos, Mode::Ts) {
        Some(hit) if hit.0 == TokenKind::QuestionDot => Some(hit.1),
        Some(_) | None => None,
    }
}

#[must_use]
pub fn scan_division_punctuator(bytes: &[u8], pos: usize) -> Option<Hit> {
    match scan_punctuator(bytes, pos, Mode::Ts) {
        Some(hit) if hit.0 == TokenKind::Slash || hit.0 == TokenKind::SlashAssign => Some(hit),
        Some(_) | None => None,
    }
}

fn split_kind(goal: Goal, kind: TokenKind) -> Option<TokenKind> {
    if !matches!(goal, Goal::Normal)
        && (kind == TokenKind::GreaterEqual
            || kind == TokenKind::RightShift
            || kind == TokenKind::RightShiftAssign
            || kind == TokenKind::UnsignedRightShift
            || kind == TokenKind::UnsignedRightShiftAssign)
    {
        return Some(TokenKind::Greater);
    }
    if matches!(goal, Goal::TypeDelimiter) {
        if kind == TokenKind::LeftShift {
            return Some(TokenKind::Less);
        }
        if kind == TokenKind::StarAssign {
            return Some(TokenKind::Star);
        }
        if kind == TokenKind::Nullish {
            return Some(TokenKind::Question);
        }
    }
    None
}

pub(super) fn contextual_after(
    bytes: &[u8],
    first: &ByteStep,
    goal: Goal,
    mode: Mode,
) -> Option<Hit> {
    match select(bytes, first.next, mode, tails(first.value)) {
        None => None,
        Some(hit) => match split_kind(goal, hit.0) {
            Some(kind) => Some((kind, first.next)),
            None => Some(hit),
        },
    }
}

#[must_use]
pub fn scan_contextual_punctuator(bytes: &[u8], pos: usize, goal: Goal, mode: Mode) -> Option<Hit> {
    match read_byte(bytes, pos) {
        Some(first) => contextual_after(bytes, &first, goal, mode),
        None => None,
    }
}

#[must_use]
pub fn scan_type_open(bytes: &[u8], pos: usize, mode: Mode) -> Option<usize> {
    match scan_contextual_punctuator(bytes, pos, Goal::TypeDelimiter, mode) {
        Some(hit) if hit.0 == TokenKind::Less => Some(hit.1),
        Some(_) | None => None,
    }
}

#[must_use]
pub fn scan_type_close(bytes: &[u8], pos: usize) -> Option<usize> {
    match scan_contextual_punctuator(bytes, pos, Goal::TypeDelimiter, Mode::Ts) {
        Some(hit) if hit.0 == TokenKind::Greater => Some(hit.1),
        Some(_) | None => None,
    }
}

#[must_use]
pub fn scan_type_prefix(bytes: &[u8], pos: usize) -> Option<Hit> {
    match scan_contextual_punctuator(bytes, pos, Goal::TypeDelimiter, Mode::Ts) {
        Some(hit) if hit.0 == TokenKind::Star || hit.0 == TokenKind::Question => Some(hit),
        Some(_) | None => None,
    }
}
