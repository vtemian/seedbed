use crate::identifier::peek;
use crate::{CssKind as K, Token, name_matches};
use CssAttribute as A;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssAttribute {
    Start,
    Wildcard,
    LocalName,
    Bare,
    Bar,
    After,
    Equals,
    Value,
    Modifier,
    Done,
    Invalid,
}

#[derive(Clone, Copy)]
enum Symbol {
    Skip,
    Space,
    Ident,
    Flag,
    String,
    Star,
    Bar,
    Equal,
    Matcher,
    Other,
}

fn delim(c: u32) -> Symbol {
    match c {
        42 => Symbol::Star,
        124 => Symbol::Bar,
        61 => Symbol::Equal,
        36 | 94 | 126 => Symbol::Matcher,
        _ => Symbol::Other,
    }
}

fn symbol(source: &[u8], t: Token) -> Symbol {
    if matches!(t.kind, K::Comment | K::Bom) {
        return Symbol::Skip;
    }
    if matches!(t.kind, K::Whitespace) {
        return Symbol::Space;
    }
    if matches!(t.kind, K::Ident) {
        if name_matches(source, t.start, t.stop, b"i")
            || name_matches(source, t.start, t.stop, b"s")
        {
            return Symbol::Flag;
        }
        return Symbol::Ident;
    }
    if matches!(t.kind, K::String) {
        return Symbol::String;
    }
    if matches!(t.kind, K::Delim) {
        return delim(peek(source, t.start).value);
    }
    Symbol::Other
}

fn require(condition: bool, next: A) -> A {
    if condition { next } else { A::Invalid }
}

fn shift(a: A, s: Symbol) -> A {
    match s {
        Symbol::Skip => a,
        Symbol::Space => match a {
            A::Bare => A::After,
            A::Start | A::After | A::Value | A::Modifier | A::Done => a,
            A::Wildcard | A::LocalName | A::Bar | A::Equals | A::Invalid => A::Invalid,
        },
        Symbol::Ident | Symbol::Flag => match a {
            A::Start => A::Bare,
            A::Bar | A::LocalName => A::After,
            A::Value => A::Modifier,
            A::Modifier => require(matches!(s, Symbol::Flag), A::Done),
            A::Wildcard | A::Bare | A::After | A::Equals | A::Done | A::Invalid => A::Invalid,
        },
        Symbol::Star if matches!(a, A::Start) => A::Wildcard,
        Symbol::Star | Symbol::Matcher => require(matches!(a, A::Bare | A::After), A::Equals),
        Symbol::Bar => match a {
            A::Start | A::Wildcard => A::LocalName,
            A::Bare => A::Bar,
            A::After => A::Equals,
            A::LocalName | A::Bar | A::Equals | A::Value | A::Modifier | A::Done | A::Invalid => {
                A::Invalid
            }
        },
        Symbol::Equal => require(
            matches!(a, A::Bare | A::After | A::Bar | A::Equals),
            A::Value,
        ),
        Symbol::String => require(matches!(a, A::Value), A::Modifier),
        Symbol::Other => A::Invalid,
    }
}

#[must_use]
pub fn attribute_step(source: &[u8], state: CssAttribute, t: Token) -> CssAttribute {
    shift(state, symbol(source, t))
}

#[must_use]
pub fn attribute_complete(state: CssAttribute) -> bool {
    matches!(state, A::Bare | A::After | A::Modifier | A::Done)
}

#[cfg(test)]
mod tests {
    use super::{A, K, attribute_complete, attribute_step};
    use crate::tokenize;

    fn read(text: &str) -> A {
        let source = text.as_bytes();
        let mut state = A::Start;
        for t in tokenize(source) {
            if t.kind != K::Eof {
                state = attribute_step(source, state, t);
            }
        }
        state
    }

    #[test]
    fn namespace_or_matcher() {
        assert!(read("x|") == A::Bar);
        assert!(read("x|=") == A::Value);
        assert!(read("x/**/|y") == A::After);
        assert!(read("x |") == A::Equals);
        assert!(read("x |/**/=y") == A::Modifier);
        for text in [
            "  |x ", "*|x", "s|i", "x|y|=z", "x*=y", "x~=y", "x^=y", "x$=y",
        ] {
            assert!(attribute_complete(read(text)), "{text}");
        }
    }

    #[test]
    fn values_flags_and_adjacency() {
        for text in ["x='v'i", "x=I S", "x=\"\" \\69 ", "i = s/**/I", "x=\\31 "] {
            assert!(attribute_complete(read(text)), "{text}");
        }
        for text in [
            "", "*", "x |y", "x| =y", "x|y|z", "*|*", "x~ =y", "x!=y", "x=", "x=1", "x=i n",
            "x=y i s", "x=fn()", "x='bad\n",
        ] {
            assert!(!attribute_complete(read(text)), "{text}");
        }
    }
}
