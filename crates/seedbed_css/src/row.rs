use crate::CssKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssBranch {
    Stylesheet,
    AtRule,
    QualifiedRule,
    Block,
    Declaration,
    Value,
    Important,
    FunctionValue,
    Parens,
    Brackets,
    Curly,
    Invalid,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssNodeKind {
    Leaf(CssKind),
    Branch(CssBranch),
}

#[derive(Clone, Copy)]
pub struct Row {
    pub kind: CssNodeKind,
    pub start: usize,
    pub stop: usize,
    pub first: usize,
}

pub(crate) fn boundary(rows: &[Row], i: usize) -> usize {
    if i == 0 { 0 } else { rows[i - 1].stop }
}

fn shape(n: Row, i: usize, cursor: usize) -> bool {
    match n.kind {
        CssNodeKind::Leaf(k) => !matches!(k, CssKind::Eof) && n.first == i && n.start < n.stop,
        CssNodeKind::Branch(k) => {
            if matches!(k, CssBranch::Stylesheet) || n.stop != cursor {
                return false;
            }
            if n.first == i {
                matches!(k, CssBranch::Value) && n.start > 0
            } else {
                n.start < n.stop
            }
        }
    }
}

#[must_use]
pub fn valid_body_row(rows: &[Row], size: usize, i: usize) -> bool {
    if i >= rows.len() {
        return false;
    }
    let n = rows[i];
    n.first <= i
        && n.stop <= size
        && n.start == boundary(rows, n.first)
        && shape(n, i, boundary(rows, i))
}

#[cfg(test)]
mod tests {
    use super::{CssBranch, CssKind, CssNodeKind, Row, valid_body_row};

    fn leaf(kind: CssKind, i: usize) -> Row {
        Row {
            kind: CssNodeKind::Leaf(kind),
            start: i,
            stop: i + 1,
            first: i,
        }
    }

    #[test]
    fn positive_token_and_in_bounds_indices() {
        let t = leaf(CssKind::Ident, 0);
        assert!(valid_body_row(&[t], 1, 0));
        assert!(!valid_body_row(&[t], 0, 0));
        assert!(!valid_body_row(&[t], 1, 1));
        assert!(!valid_body_row(&[], 0, usize::MAX));
        let mut bad = t;
        bad.first = usize::MAX;
        assert!(!valid_body_row(&[bad], 1, 0));
        assert!(!valid_body_row(&[Row { stop: 0, ..t }], 1, 0));
        assert!(!valid_body_row(&[leaf(CssKind::Eof, 0)], 1, 0));
        assert!(!valid_body_row(&[t, t], 1, 1));
    }

    #[test]
    fn range_of_children_or_empty_value() {
        let t = leaf(CssKind::Colon, 0);
        let mut n = Row {
            kind: CssNodeKind::Branch(CssBranch::Value),
            start: 1,
            stop: 1,
            first: 1,
        };
        assert!(valid_body_row(&[t, n], 1, 1));
        assert!(!valid_body_row(&[t, Row { stop: 2, ..n }], 2, 1));
        n.kind = CssNodeKind::Branch(CssBranch::Declaration);
        assert!(!valid_body_row(&[t, n], 1, 1));
        n.first = 0;
        assert!(!valid_body_row(&[t, n], 1, 1));
        n.start = 0;
        assert!(valid_body_row(&[t, n], 1, 1));
        n.kind = CssNodeKind::Branch(CssBranch::Stylesheet);
        assert!(!valid_body_row(&[t, n], 1, 1));
    }

    #[test]
    fn no_empty_first_value_or_zero_width_wrapper() {
        let empty = Row {
            kind: CssNodeKind::Branch(CssBranch::Value),
            start: 0,
            stop: 0,
            first: 0,
        };
        assert!(!valid_body_row(&[empty], 0, 0));
        let t = leaf(CssKind::Colon, 0);
        let value = Row {
            start: 1,
            stop: 1,
            first: 1,
            ..empty
        };
        let block = Row {
            kind: CssNodeKind::Branch(CssBranch::Block),
            ..value
        };
        assert!(!valid_body_row(&[t, value, block], 1, 2));
    }
}
