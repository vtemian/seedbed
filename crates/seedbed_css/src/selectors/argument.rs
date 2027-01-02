use crate::priority::trivia;
use crate::{CssKind as K, Token, name_matches};
use CssArgument as A;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssArgument {
    Direction,
    Language,
    AfterLanguage,
    Highlight,
    Done,
    Invalid,
}

fn reserved_name(source: &[u8], t: Token) -> bool {
    name_matches(source, t.start, t.stop, b"default")
        || name_matches(source, t.start, t.stop, b"initial")
        || name_matches(source, t.start, t.stop, b"inherit")
        || name_matches(source, t.start, t.stop, b"unset")
        || name_matches(source, t.start, t.stop, b"revert")
        || name_matches(source, t.start, t.stop, b"revert-layer")
}

#[must_use]
pub fn argument_step(source: &[u8], state: A, t: Token) -> A {
    if trivia(t.kind) {
        return state;
    }
    match state {
        A::Direction if matches!(t.kind, K::Ident) => A::Done,
        A::Language if matches!(t.kind, K::Ident | K::String) => A::AfterLanguage,
        A::AfterLanguage if matches!(t.kind, K::Comma) => A::Language,
        A::Highlight if matches!(t.kind, K::Ident) && !reserved_name(source, t) => A::Done,
        A::Direction | A::Language | A::AfterLanguage | A::Highlight | A::Done | A::Invalid => {
            A::Invalid
        }
    }
}

#[must_use]
pub fn argument_complete(state: A) -> bool {
    matches!(state, A::Done | A::AfterLanguage)
}

#[cfg(test)]
mod tests {
    use super::{A, K, argument_complete, argument_step};
    use crate::tokenize;

    fn accepts(mut state: A, text: &str) -> bool {
        let source = text.as_bytes();
        for t in tokenize(source) {
            if t.kind != K::Eof {
                state = argument_step(source, state, t);
            }
        }
        argument_complete(state)
    }

    #[test]
    fn direction_takes_any_single_identifier() {
        for text in ["ltr", " RTL ", "auto", "inherit", "\\31 ", "/**/α"] {
            assert!(accepts(A::Direction, text), "{text}");
        }
        for text in ["", "/**/", "'ltr'", "l/**/tr", "rtl,ltr", "2"] {
            assert!(!accepts(A::Direction, text), "{text}");
        }
    }

    #[test]
    fn languages_require_a_range_after_every_comma() {
        for text in ["fr", "''", r#""*""#, "\\*", "zh-Hant, '*' /**/, de"] {
            assert!(accepts(A::Language, text), "{text}");
        }
        for text in ["", "*", ",en", "en,", "en fr", "en,,fr", "'en\n", "a()"] {
            assert!(!accepts(A::Language, text), "{text}");
        }
    }

    #[test]
    fn custom_highlight_name_excludes_decoded_keywords() {
        for text in ["mark", "none", "--accent", "Δ", "initials", "default-"] {
            assert!(accepts(A::Highlight, text), "{text}");
        }
        for text in [
            "",
            "'accent'",
            "a,b",
            "default",
            "iNiTiaL",
            "inherit",
            "unset",
            "revert",
            "revert-layer",
            "D\\65 fault",
            "REVERT-\\4c AYER",
        ] {
            assert!(!accepts(A::Highlight, text), "{text}");
        }
    }
}
