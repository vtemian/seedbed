use crate::head::kind_at;
use crate::priority::{item_end, skip_trivia};
use crate::{CssBranch, CssKind, CssLinks, Token, component_end, declaration_head, is_important};

fn first_brace(tokens: &[Token], table: &CssLinks, mut i: usize) -> Option<usize> {
    while !item_end(tokens, i) {
        if kind_at(tokens, i, CssKind::OpenBrace) {
            return Some(i);
        }
        let next = component_end(table, i);
        if next <= i {
            return None;
        }
        i = next;
    }
    None
}

fn ordinary_value(source: &[u8], tokens: &[Token], table: &CssLinks, start: usize) -> bool {
    let value = skip_trivia(tokens, start);
    let Some(i) = first_brace(tokens, table, value) else {
        return true;
    };
    if i != value {
        return false;
    }
    let tail = skip_trivia(tokens, component_end(table, i));
    item_end(tokens, tail) || is_important(source, tokens, tail)
}

#[must_use]
pub fn classify(
    source: &[u8],
    tokens: &[Token],
    table: &CssLinks,
    i: usize,
    nested: bool,
) -> CssBranch {
    if kind_at(tokens, i, CssKind::AtKeyword) {
        return CssBranch::AtRule;
    }
    let Some((colon, custom)) = declaration_head(source, tokens, i) else {
        return CssBranch::QualifiedRule;
    };
    if custom {
        return if nested {
            CssBranch::Declaration
        } else {
            CssBranch::Invalid
        };
    }
    if nested && ordinary_value(source, tokens, table, colon + 1) {
        return CssBranch::Declaration;
    }
    CssBranch::QualifiedRule
}

#[cfg(test)]
mod tests {
    use super::{classify, first_brace};
    use crate::{CssBranch, component_links, tokenize};

    fn item(src: &[u8], nested: bool) -> CssBranch {
        let ts = tokenize(src);
        classify(src, &ts, &component_links(&ts), 0, nested)
    }

    #[test]
    fn distinguish_nested_rules_from_declarations() {
        for src in [
            "x:",
            "x: {",
            "x:{}!/**/IMP\\4f RTANT;",
            "x:/**/{} /*",
            "x:f([;]{})}",
            "x:a; y:hover {}",
            "x:f([)]",
            "\\2d -v:1{}2",
        ] {
            assert!(
                item(src.as_bytes(), true) == CssBranch::Declaration,
                "{src}"
            );
        }
        for src in [
            "b:hover {}",
            "x:{}!important z;",
            "x:f(;{}){} y:2",
            "x:{}{}",
        ] {
            assert!(
                item(src.as_bytes(), true) == CssBranch::QualifiedRule,
                "{src}"
            );
        }
        assert!(item(b"x:{}", false) == CssBranch::QualifiedRule);
        assert!(item(b"--x:hover{}", false) == CssBranch::Invalid);
        assert!(item(b"@media {}", false) == CssBranch::AtRule);
        assert!(item(b"@nested;", true) == CssBranch::AtRule);
    }

    #[test]
    fn jump_over_components_and_stop_at_slice_limits() {
        let ts = tokenize(b"x:f(;{}){}");
        assert_eq!(first_brace(&ts, &component_links(&ts), 2), Some(7));
        assert_eq!(first_brace(&ts, &component_links(&[]), 2), None);
        assert_eq!(first_brace(&ts, &component_links(&ts), usize::MAX), None);
        let ts = tokenize(&[b'('; 4096]);
        assert_eq!(first_brace(&ts, &component_links(&ts), 0), None);
        let ts = tokenize(&[b','; 4096]);
        assert_eq!(first_brace(&ts, &component_links(&ts), 0), None);
    }
}
