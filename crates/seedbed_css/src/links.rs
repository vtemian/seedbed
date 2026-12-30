use crate::{CssKind, Token};
use alloc::vec::Vec;

pub struct CssLinks {
    slots: Vec<usize>,
}

pub(crate) fn close_for(kind: CssKind) -> Option<CssKind> {
    match kind {
        CssKind::Function | CssKind::OpenParen => Some(CssKind::CloseParen),
        CssKind::OpenBracket => Some(CssKind::CloseBracket),
        CssKind::OpenBrace => Some(CssKind::CloseBrace),
        CssKind::Bom
        | CssKind::Whitespace
        | CssKind::Comment
        | CssKind::Ident
        | CssKind::AtKeyword
        | CssKind::Hash
        | CssKind::IdHash
        | CssKind::String
        | CssKind::BadString
        | CssKind::Url
        | CssKind::BadUrl
        | CssKind::Delim
        | CssKind::Number
        | CssKind::Percentage
        | CssKind::Dimension
        | CssKind::Cdo
        | CssKind::Cdc
        | CssKind::Colon
        | CssKind::Semicolon
        | CssKind::Comma
        | CssKind::CloseParen
        | CssKind::CloseBracket
        | CssKind::CloseBrace
        | CssKind::Eof => None,
    }
}

fn closes(open: CssKind, next: CssKind) -> bool {
    match close_for(open) {
        Some(expected) => expected == next,
        None => false,
    }
}

#[must_use]
pub fn component_links(tokens: &[Token]) -> CssLinks {
    let mut slots = Vec::new();
    let mut top = tokens.len();
    let mut i = 0;
    while i < tokens.len() {
        let kind = tokens[i].kind;
        let end = i + 1;
        if close_for(kind).is_some() {
            slots.push(top);
            top = i;
        } else {
            if top < i && closes(tokens[top].kind, kind) {
                let parent = slots[top];
                slots[top] = end;
                top = parent;
            }
            slots.push(end);
        }
        i = end;
    }
    CssLinks { slots }
}

#[must_use]
pub fn component_end(links: &CssLinks, i: usize) -> usize {
    if i < links.slots.len() && links.slots[i] > i {
        return links.slots[i];
    }
    links.slots.len()
}

#[cfg(test)]
mod tests {
    use super::{component_end, component_links};
    use crate::tokenize;

    fn ends(source: &[u8], expected: &[usize]) {
        let ts = tokenize(source);
        let links = component_links(&ts);
        assert_eq!(ts.len(), expected.len());
        for (i, end) in expected.iter().enumerate() {
            assert_eq!(component_end(&links, i), *end);
        }
        assert_eq!(component_end(&links, usize::MAX), ts.len());
    }

    #[test]
    fn only_the_innermost_group_can_close() {
        ends(b"", &[1]);
        ends(b"f([)])", &[5, 4, 3, 4, 5, 6]);
        ends(b"f([)]", &[5, 4, 3, 4, 5]);
        ends(b"{(}", &[4, 4, 3, 4]);
        ends(b"{()};", &[4, 3, 3, 4, 5, 6]);
        ends(b"[]()}", &[2, 2, 4, 4, 5, 6]);
        ends(b"url(]){'}'}", &[1, 4, 3, 4, 5]);
    }

    #[test]
    fn unfinished_stack_reaches_eof() {
        let ts = tokenize(&[b'('; 4096]);
        let links = component_links(&ts);
        for i in 0..ts.len() {
            assert_eq!(component_end(&links, i), ts.len());
        }
    }
}
