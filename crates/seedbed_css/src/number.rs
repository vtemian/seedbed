use crate::identifier::peek;
use crate::{CssRun, run_end};

fn after_sign(source: &[u8], pos: usize) -> usize {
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

#[cfg(test)]
mod tests {
    use super::number_end;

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
}
