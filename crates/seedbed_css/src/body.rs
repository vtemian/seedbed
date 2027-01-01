use crate::{Row, valid_body_row};

fn children(rows: &[Row], lo: usize, mut pos: usize) -> bool {
    while pos > lo {
        pos = rows[pos - 1].first;
        if pos < lo {
            return false;
        }
    }
    true
}

#[must_use]
pub fn check_body(rows: &[Row], size: usize, stop: usize) -> bool {
    if stop > rows.len() {
        return false;
    }
    let mut i = 0;
    while i < stop {
        if !valid_body_row(rows, size, i) || !children(rows, rows[i].first, i) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::{Row, check_body, valid_body_row};
    use crate::CssBranch::{Block, Invalid, Parens};
    use crate::CssKind::{CloseParen, OpenParen};
    use crate::CssNodeKind;
    use crate::CssNodeKind::{Branch, Leaf};
    use alloc::vec::Vec;

    fn row(kind: CssNodeKind, start: usize, stop: usize, first: usize) -> Row {
        Row {
            kind,
            start,
            stop,
            first,
        }
    }

    #[test]
    fn crossing_subtrees_pass_local_checks_only() {
        let mut rows = [
            row(Leaf(OpenParen), 0, 1, 0),
            row(Leaf(CloseParen), 1, 2, 1),
            row(Branch(Parens), 0, 2, 0),
            row(Branch(Invalid), 1, 2, 1),
        ];
        assert!(check_body(&rows, 2, 3));
        assert!(valid_body_row(&rows, 2, 3));
        assert!(!check_body(&rows, 2, 4));
        rows[3] = row(Branch(Invalid), 0, 2, 0);
        assert!(check_body(&rows, 2, 4));
    }

    #[test]
    fn reject_bad_indices_before_walking() {
        let rows = [row(Branch(Block), 0, 1, 1), row(Branch(Invalid), 0, 1, 0)];
        assert!(check_body(&rows, 1, 0));
        assert!(!check_body(&rows, 1, 2));
        assert!(!check_body(&[], 0, usize::MAX));
    }

    #[test]
    fn deep_and_wide_forests() {
        let mut rows = Vec::new();
        for i in 0..4096 {
            rows.push(row(Leaf(OpenParen), i, i + 1, i));
        }
        rows.push(row(Branch(Parens), 0, 4096, 0));
        for _ in 0..4096 {
            rows.push(row(Branch(Invalid), 0, 4096, 0));
        }
        assert!(check_body(&rows, 4096, rows.len()));
    }
}
