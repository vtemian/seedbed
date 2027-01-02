use crate::run::{digit, run_point};
use crate::{CssRun, name_matches, name_prefix_end};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssNTerm {
    Plain,
    Dash,
    DashDigits,
}

fn digit_tail(source: &[u8], mut pos: usize, stop: usize) -> bool {
    while pos < stop {
        match run_point(source, pos, CssRun::Name) {
            Some(s) if digit(s.value) => pos = s.next,
            Some(_) | None => return false,
        }
    }
    pos == stop
}

#[must_use]
pub fn n_term(source: &[u8], start: usize, stop: usize) -> Option<CssNTerm> {
    if name_matches(source, start, stop, b"n") {
        return Some(CssNTerm::Plain);
    }
    match name_prefix_end(source, start, stop, b"n-") {
        Some(i) if i == stop => Some(CssNTerm::Dash),
        Some(i) if digit_tail(source, i, stop) => Some(CssNTerm::DashDigits),
        Some(_) | None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{CssNTerm as N, n_term};

    #[test]
    fn units_and_identifiers_use_decoded_code_points() {
        for (text, expected) in [
            ("n", N::Plain),
            ("\\4E ", N::Plain),
            ("N-", N::Dash),
            ("\\6e \\2D ", N::Dash),
            ("n-034", N::DashDigits),
            ("N-\\31 2", N::DashDigits),
            ("\\6e -\\35 ", N::DashDigits),
        ] {
            assert!(
                n_term(text.as_bytes(), 0, text.len()) == Some(expected),
                "{text}"
            );
        }
        assert!(n_term(b"+2n-1", 2, 5) == Some(N::DashDigits));
        let long = alloc::format!("n-{}", "3".repeat(4096));
        assert!(n_term(long.as_bytes(), 0, long.len()) == Some(N::DashDigits));
    }

    #[test]
    fn digits_must_be_ascii_and_fill_the_remaining_span() {
        for text in ["", "-n", "n--", "n-+1", "n-１", "n-\\660", "n-1e3", "n- 2"] {
            assert!(n_term(text.as_bytes(), 0, text.len()).is_none(), "{text}");
        }
        assert!(n_term(b"n-\\31 2", 0, 4).is_none());
        assert!(n_term(b"n-\xff", 0, 3).is_none());
        assert!(n_term(b"n-1", 0, usize::MAX).is_none());
        assert!(n_term(b"n-", 2, 1).is_none());
    }
}
