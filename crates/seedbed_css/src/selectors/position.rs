use crate::identifier::peek;
use crate::{CssKind as K, Token};
use Atom as S;
use CssPosition as P;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssPosition {
    Start,
    Relative,
    Gap,
    TypeName,
    Universal,
    Compound,
    Dot,
    Colon,
    DoubleColon,
    LocalName,
    Bar,
    NamedBar,
    Column,
    Invalid,
}

#[derive(Clone, Copy)]
enum Atom {
    Skip,
    Space,
    Ident,
    Star,
    Bar,
    Dot,
    Id,
    Brackets,
    Nesting,
    Colon,
    Function,
    Combinator,
    Other,
}

fn delim(c: u32) -> Atom {
    match c {
        42 => S::Star,
        124 => S::Bar,
        46 => S::Dot,
        38 => S::Nesting,
        43 | 62 | 126 => S::Combinator,
        _ => S::Other,
    }
}

fn atom(source: &[u8], t: Token) -> Atom {
    match t.kind {
        K::Comment | K::Bom => S::Skip,
        K::Whitespace => S::Space,
        K::Ident => S::Ident,
        K::IdHash => S::Id,
        K::OpenBracket => S::Brackets,
        K::Colon => S::Colon,
        K::Function => S::Function,
        K::Delim => delim(peek(source, t.start).value),
        K::AtKeyword
        | K::Hash
        | K::String
        | K::BadString
        | K::Url
        | K::BadUrl
        | K::Number
        | K::Percentage
        | K::Dimension
        | K::Cdo
        | K::Cdc
        | K::Semicolon
        | K::Comma
        | K::OpenParen
        | K::CloseParen
        | K::CloseBracket
        | K::OpenBrace
        | K::CloseBrace
        | K::Eof => S::Other,
    }
}

fn leading(p: P) -> bool {
    matches!(p, P::Start | P::Relative | P::Gap)
}

#[must_use]
pub fn selector_complete(p: CssPosition) -> bool {
    matches!(p, P::TypeName | P::Universal | P::Compound | P::Gap)
}

fn bar(p: P) -> P {
    match p {
        P::Start => P::LocalName,
        P::Relative | P::Gap | P::Universal => P::Bar,
        P::TypeName => P::NamedBar,
        P::Compound => P::Column,
        P::NamedBar | P::Bar | P::Column => P::Start,
        P::Dot | P::Colon | P::DoubleColon | P::LocalName | P::Invalid => P::Invalid,
    }
}

fn type_or_name(p: P, s: S) -> P {
    if leading(p) {
        return if matches!(s, S::Star) {
            P::Universal
        } else {
            P::TypeName
        };
    }
    if matches!(p, P::LocalName | P::NamedBar | P::Bar) {
        return P::Compound;
    }
    if matches!(s, S::Ident) && matches!(p, P::Dot | P::Colon | P::DoubleColon) {
        return P::Compound;
    }
    P::Invalid
}

fn require(condition: bool, p: P) -> P {
    if condition { p } else { P::Invalid }
}

fn shift(p: P, s: S) -> P {
    let simple = leading(p) || selector_complete(p);
    match s {
        S::Skip => p,
        S::Space if leading(p) => p,
        S::Space => require(selector_complete(p), P::Gap),
        S::Ident | S::Star => type_or_name(p, s),
        S::Id | S::Nesting | S::Brackets => require(simple, P::Compound),
        S::Bar => bar(p),
        S::Dot => require(simple, P::Dot),
        S::Colon if matches!(p, P::Colon) => P::DoubleColon,
        S::Colon => require(simple, P::Colon),
        S::Function => require(matches!(p, P::Colon | P::DoubleColon), P::Compound),
        S::Combinator => require(matches!(p, P::Relative) || selector_complete(p), P::Start),
        S::Other => P::Invalid,
    }
}

#[must_use]
pub fn selector_step(source: &[u8], p: CssPosition, t: Token) -> CssPosition {
    shift(p, atom(source, t))
}

#[cfg(test)]
mod tests {
    use super::{K, P, selector_complete, selector_step};
    use crate::tokenize;

    fn read(text: &str, mut p: P) -> P {
        let source = text.as_bytes();
        for t in tokenize(source) {
            if t.kind != K::Eof {
                p = selector_step(source, p, t);
            }
        }
        p
    }

    #[test]
    fn types_ids_and_class_names() {
        for text in [
            " a.b#c ",
            "svg|a",
            "|a",
            "*|*",
            "|*",
            "#\\31 a",
            ".\\31 a",
            "a/**/.b",
            "a b",
            "x:y::z",
            "a > b + c~d",
            "x||y",
            ".x||*|a",
            "a |b",
            "a|/**/|b",
        ] {
            assert!(selector_complete(read(text, P::Start)), "{text}");
        }
        for text in [
            "", "/**/", "#12", ".1", ". a", "*a", "a/**/b", "a|", "a| b", ".x|y", "x|y|z", "a+~b",
            "a::", "a:::b", ": x", "||a", "a| |b", "a > ",
        ] {
            assert!(!selector_complete(read(text, P::Start)), "{text}");
        }
    }

    #[test]
    fn relative_combinators_and_pending_prefixes() {
        for text in ["  > a", " + .b", "~*", "||a"] {
            assert!(!selector_complete(read(text, P::Start)));
            assert!(selector_complete(read(text, P::Relative)));
        }
        assert!(read("x/**/|", P::Start) == P::NamedBar);
        assert!(read("*|", P::Start) == P::Bar);
        assert!(read(".x |", P::Start) == P::Bar);
        assert!(read(".x|", P::Start) == P::Column);
        assert!(read("||", P::Relative) == P::Start);
        assert!(read("||+a", P::Relative) == P::Invalid);
    }
}
