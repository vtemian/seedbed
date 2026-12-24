use crate::scanner::string::{StringQuote, Utf16Units, replay_string_unit, scan_string_literal};

#[derive(Clone, Copy)]
enum Prefix {
    Start,
    C,
    Co,
    Con,
    Cons,
    Const,
    Constr,
    Constru,
    Construc,
    Construct,
    Constructo,
    Complete,
}

fn advance(prefix: Prefix, value: u32) -> Option<Prefix> {
    let (expected, next) = match prefix {
        Prefix::Start => (99, Prefix::C),
        Prefix::C => (111, Prefix::Co),
        Prefix::Co => (110, Prefix::Con),
        Prefix::Con => (115, Prefix::Cons),
        Prefix::Cons => (116, Prefix::Const),
        Prefix::Const => (114, Prefix::Constr),
        Prefix::Constr => (117, Prefix::Constru),
        Prefix::Constru => (99, Prefix::Construc),
        Prefix::Construc => (116, Prefix::Construct),
        Prefix::Construct => (111, Prefix::Constructo),
        Prefix::Constructo => (114, Prefix::Complete),
        Prefix::Complete => return None,
    };
    if value == expected { Some(next) } else { None }
}

fn consume(prefix: Prefix, units: &Utf16Units) -> Option<Prefix> {
    match units {
        Utf16Units::Empty => Some(prefix),
        Utf16Units::Single(value) => advance(prefix, *value),
        Utf16Units::Pair(high, low) => match advance(prefix, *high) {
            Some(next) => advance(next, *low),
            None => None,
        },
    }
}

fn matches_word(src: &[u8], quote: StringQuote, mut pos: usize, stop: usize) -> bool {
    let mut prefix = Prefix::Start;
    while pos < stop {
        let Some(unit) = replay_string_unit(src, pos, stop, quote) else {
            return false;
        };
        let Some(next) = consume(prefix, &unit.units) else {
            return false;
        };
        prefix = next;
        pos = unit.next;
    }
    matches!(prefix, Prefix::Complete)
}

pub(super) fn decoded(src: &[u8], start: usize) -> Option<bool> {
    let Ok(Some(literal)) = scan_string_literal(src, start) else {
        return None;
    };
    Some(matches_word(
        src,
        literal.quote,
        literal.span.start + 1,
        literal.span.stop - 1,
    ))
}
