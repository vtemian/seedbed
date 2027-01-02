use crate::{CssAnbToken as T, CssNTerm, Token, anb_token};
use CssAnb as A;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssAnb {
    Start,
    Plus,
    AfterN,
    Offset,
    Done,
    Filter,
    Invalid,
}

#[must_use]
pub fn anb_complete(state: A) -> bool {
    matches!(state, A::AfterN | A::Done)
}

fn after_term(term: CssNTerm) -> A {
    match term {
        CssNTerm::Plain => A::AfterN,
        CssNTerm::Dash => A::Offset,
        CssNTerm::DashDigits => A::Done,
    }
}

fn require(condition: bool, next: A) -> A {
    if condition { next } else { A::Invalid }
}

fn shift(state: A, token: T, allow_filter: bool) -> A {
    if matches!(state, A::Filter) {
        return A::Invalid;
    }
    match token {
        T::Skip => state,
        T::Space => require(!matches!(state, A::Plus), state),
        T::Plus if matches!(state, A::Start) => A::Plus,
        T::Plus | T::Minus => require(matches!(state, A::AfterN), A::Offset),
        T::Parity => require(matches!(state, A::Start), A::Done),
        T::Signed => require(matches!(state, A::Start | A::AfterN), A::Done),
        T::Unsigned => require(matches!(state, A::Start | A::Offset), A::Done),
        T::Bare(n) => require(matches!(state, A::Start | A::Plus), after_term(n)),
        T::Scaled(n) => require(matches!(state, A::Start), after_term(n)),
        T::Filter => require(allow_filter && anb_complete(state), A::Filter),
        T::Other => A::Invalid,
    }
}

#[must_use]
pub fn anb_step(source: &[u8], state: A, t: Token, allow_filter: bool) -> A {
    shift(state, anb_token(source, t), allow_filter)
}

#[cfg(test)]
mod tests {
    use super::{A, anb_complete, anb_step};
    use crate::{CssKind, tokenize};

    fn read(text: &str, allow_filter: bool) -> A {
        let bytes = text.as_bytes();
        let mut state = A::Start;
        for t in tokenize(bytes) {
            if t.kind != CssKind::Eof {
                state = anb_step(bytes, state, t, allow_filter);
            }
        }
        state
    }

    #[test]
    fn integer_and_progression_forms() {
        for text in [
            "even",
            " ODD ",
            "-1",
            "+0",
            "n",
            "-n",
            "+N",
            "2n",
            "+2n",
            "-2n",
            "+/**/n",
            "+n-3",
            "-n-0",
            "n- 5",
            "2n-/**/1",
            "n/**/-1",
            "n + 4",
            "+n +5",
            "2N-3",
            "-N - 4",
            "-n- 3",
            "+N- 4",
            "2n + 4",
            "2n -5",
            "N-\\31 2",
            "2\\6e -\\35 ",
        ] {
            assert!(anb_complete(read(text, false)), "{text}");
        }
    }

    #[test]
    fn signs_and_offsets_must_agree() {
        for text in [
            "", " ", "2 n", "+ n", "+/**/-n", "+/**/2n", "- n", "+", "n+", "n-", "n- +1", "n 1",
            "n+-1", "n + -1", "2n- -1", "n--1", "2-n", "n-1+2", "odd + 1", "n+1.0", "1.0n", "2e0n",
            "n + 1e0", "n-\\660", "n-1of",
        ] {
            assert!(!anb_complete(read(text, true)), "{text}");
        }
    }

    #[test]
    fn of_requires_a_complete_formula_and_permission() {
        for text in ["odd of", "-2 OF", "n/**/of", "3n-1 of", "1 \\6f f"] {
            assert!(read(text, true) == A::Filter, "{text}");
            assert!(read(text, false) == A::Invalid, "{text}");
        }
        for text in ["of", "n- of", "+of", "n + of", "1of", "even of("] {
            assert!(read(text, true) == A::Invalid, "{text}");
        }
        assert!(!anb_complete(A::Filter));
    }
}
