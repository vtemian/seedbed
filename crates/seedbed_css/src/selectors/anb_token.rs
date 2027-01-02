use crate::identifier::peek;
use crate::number::after_sign;
use crate::{
    CssKind as K, CssNTerm, CssRun, Token, n_term, name_matches, name_prefix_end, run_end,
};
use CssAnbToken as T;

#[derive(Clone, Copy)]
pub enum CssAnbToken {
    Skip,
    Space,
    Plus,
    Minus,
    Unsigned,
    Signed,
    Parity,
    Filter,
    Bare(CssNTerm),
    Scaled(CssNTerm),
    Other,
}

fn term(source: &[u8], start: usize, stop: usize, bare: bool) -> T {
    match n_term(source, start, stop) {
        Some(n) if bare => T::Bare(n),
        Some(n) => T::Scaled(n),
        None => T::Other,
    }
}

fn name(source: &[u8], start: usize, stop: usize) -> T {
    if name_matches(source, start, stop, b"odd") || name_matches(source, start, stop, b"even") {
        return T::Parity;
    }
    if name_matches(source, start, stop, b"of") {
        return T::Filter;
    }
    match name_prefix_end(source, start, stop, b"-") {
        Some(i) => term(source, i, stop, false),
        None => term(source, start, stop, true),
    }
}

fn number(source: &[u8], start: usize, stop: usize, dimension: bool) -> T {
    let digits = after_sign(source, start);
    let end = run_end(source, digits, CssRun::Digits);
    if end <= digits {
        return T::Other;
    }
    if dimension {
        return term(source, end, stop, false);
    }
    if end != stop {
        return T::Other;
    }
    if digits == start {
        T::Unsigned
    } else {
        T::Signed
    }
}

#[must_use]
pub fn anb_token(source: &[u8], t: Token) -> T {
    if matches!(t.kind, K::Bom | K::Comment) {
        return T::Skip;
    }
    if matches!(t.kind, K::Whitespace) {
        return T::Space;
    }
    if matches!(t.kind, K::Ident) {
        return name(source, t.start, t.stop);
    }
    if matches!(t.kind, K::Number | K::Dimension) {
        return number(source, t.start, t.stop, matches!(t.kind, K::Dimension));
    }
    if matches!(t.kind, K::Delim) {
        return match peek(source, t.start).value {
            43 => T::Plus,
            45 => T::Minus,
            _ => T::Other,
        };
    }
    T::Other
}

#[cfg(test)]
mod tests {
    use super::{CssNTerm as N, T, anb_token};
    use crate::tokenize;

    fn read(text: &str) -> T {
        let bytes = text.as_bytes();
        let tokens = tokenize(bytes);
        assert_eq!(tokens.len(), 2, "{text}");
        anb_token(bytes, tokens[0])
    }

    #[test]
    fn signs_and_integer_flags() {
        assert!(matches!(read("0"), T::Unsigned));
        assert!(matches!(read("+0"), T::Signed));
        assert!(matches!(read("-0"), T::Signed));
        assert!(matches!(read("-"), T::Minus));
        assert!(matches!(read("+"), T::Plus));
        assert!(matches!(read(&"7".repeat(4096)), T::Unsigned));
        for text in ["1.0", "1e0", "-.5", "2%", "1.0n", "2e0n", "2-n", "1of"] {
            assert!(matches!(read(text), T::Other), "{text}");
        }
    }

    #[test]
    fn leading_plus_can_precede_only_a_bare_term() {
        assert!(matches!(read("N-"), T::Bare(N::Dash)));
        assert!(matches!(read("-n-\\31 "), T::Scaled(N::DashDigits)));
        assert!(matches!(read("\\2d N"), T::Scaled(N::Plain)));
        assert!(matches!(read("2\\6e -\\35 "), T::Scaled(N::DashDigits)));
        assert!(matches!(read("+1N-"), T::Scaled(N::Dash)));
        assert!(matches!(read("oDD"), T::Parity));
        assert!(matches!(read("e\\76 en"), T::Parity));
        assert!(matches!(read("\\6f F"), T::Filter));
        assert!(matches!(read("of("), T::Other));
        assert!(matches!(read("/**/"), T::Skip));
        assert!(matches!(read(" "), T::Space));
    }
}
