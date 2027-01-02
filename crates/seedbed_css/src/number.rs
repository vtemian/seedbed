use crate::identifier::peek;
use crate::{CssKind, CssRun, Token, run_end, starts_identifier};

pub(crate) fn after_sign(source: &[u8], pos: usize) -> usize {
    let s = peek(source, pos);
    if matches!(s.value, 43 | 45) {
        s.next
    } else {
        pos
    }
}

fn with_digits(source: &[u8], fallback: usize, pos: usize) -> usize {
    let stop = run_end(source, pos, CssRun::Digits);
    if pos < stop { stop } else { fallback }
}

fn fraction_end(source: &[u8], pos: usize) -> usize {
    let s = peek(source, pos);
    if s.value == 46 {
        with_digits(source, pos, s.next)
    } else {
        pos
    }
}

fn exponent_end(source: &[u8], pos: usize) -> usize {
    let s = peek(source, pos);
    if matches!(s.value, 69 | 101) {
        with_digits(source, pos, after_sign(source, s.next))
    } else {
        pos
    }
}

#[must_use]
pub fn number_end(source: &[u8], pos: usize) -> Option<usize> {
    let start = after_sign(source, pos);
    let whole = run_end(source, start, CssRun::Digits);
    let stop = fraction_end(source, whole);
    if start < stop {
        Some(exponent_end(source, stop))
    } else {
        None
    }
}

#[must_use]
pub fn numeric_token(source: &[u8], start: usize) -> Option<Token> {
    match number_end(source, start) {
        None => None,
        Some(stop) if starts_identifier(source, stop) => Some(Token {
            kind: CssKind::Dimension,
            start,
            stop: run_end(source, stop, CssRun::Name),
        }),
        Some(stop) => {
            let s = peek(source, stop);
            if s.value == 37 {
                return Some(Token {
                    kind: CssKind::Percentage,
                    start,
                    stop: s.next,
                });
            }
            Some(Token {
                kind: CssKind::Number,
                start,
                stop,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CssKind, number_end, numeric_token};

    #[test]
    fn signed_fraction_and_exponent() {
        for (text, stop) in [
            ("-.5e+2px", 6),
            ("+19.2E-3%", 8),
            ("1e0", 3),
            (".1.2", 2),
            ("5.", 1),
            ("1e+", 1),
            ("1.E-2", 1),
            ("3e--4", 1),
            ("0x76", 1),
        ] {
            assert_eq!(number_end(text.as_bytes(), 0), Some(stop), "{text}");
        }
        assert_eq!(number_end(b"#0012\xff", 1), Some(5));
    }

    #[test]
    fn no_number_without_digits() {
        for text in ["", "+.", "-e1", "--1", " .1", ".", "e3", "１", "\\31"] {
            assert_eq!(number_end(text.as_bytes(), 0), None, "{text}");
        }
        assert_eq!(number_end(b"1", usize::MAX), None);
    }

    #[test]
    fn numeric_suffixes() {
        for (text, kind, stop) in [
            ("-.5e+2px", CssKind::Dimension, 8),
            ("1e+", CssKind::Dimension, 2),
            ("1e-2%", CssKind::Percentage, 5),
            ("1-2", CssKind::Number, 1),
            ("1--2", CssKind::Dimension, 4),
            ("2%px", CssKind::Percentage, 2),
            ("1\\%", CssKind::Dimension, 3),
            ("2\\70 x", CssKind::Dimension, 6),
            ("3\\\n", CssKind::Number, 1),
            ("3\u{a0}", CssKind::Number, 1),
            ("4🌱", CssKind::Dimension, 5),
        ] {
            let token = numeric_token(text.as_bytes(), 0);
            assert!(token.is_some_and(|t| t.kind == kind), "{text}");
            assert_eq!(token.map(|t| (t.start, t.stop)), Some((0, stop)), "{text}");
        }
        let token = numeric_token(b" 3\xff", 1);
        assert!(token.is_some_and(|t| t.kind == CssKind::Dimension && t.stop == 3));
        assert!(numeric_token(b".em", 0).is_none());
    }
}
