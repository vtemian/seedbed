use crate::row::boundary;
use crate::{CssBranch, CssKind, CssNodeKind, Row, check_body};

fn eof_row(n: Row, size: usize, i: usize) -> bool {
    matches!(n.kind, CssNodeKind::Leaf(CssKind::Eof))
        && n.start == size
        && n.stop == size
        && n.first == i
}

fn root_row(n: Row, size: usize) -> bool {
    matches!(n.kind, CssNodeKind::Branch(CssBranch::Stylesheet))
        && n.start == 0
        && n.stop == size
        && n.first == 0
}

#[must_use]
pub fn check(rows: &[Row], size: usize) -> bool {
    if rows.len() < 2 {
        return false;
    }
    let i = rows.len() - 2;
    check_body(rows, size, i)
        && boundary(rows, i) == size
        && eof_row(rows[i], size, i)
        && root_row(rows[i + 1], size)
}

#[cfg(test)]
mod tests {
    use super::{CssBranch, CssKind, CssNodeKind, Row, check};

    fn eof(size: usize, first: usize) -> Row {
        Row {
            kind: CssNodeKind::Leaf(CssKind::Eof),
            start: size,
            stop: size,
            first,
        }
    }

    fn root(size: usize) -> Row {
        Row {
            kind: CssNodeKind::Branch(CssBranch::Stylesheet),
            start: 0,
            stop: size,
            first: 0,
        }
    }

    #[test]
    fn empty_stylesheet_needs_exactly_two_rows() {
        let e = eof(0, 0);
        let r = root(0);
        assert!(check(&[e, r], 0));
        assert!(!check(&[], 0));
        assert!(!check(&[e], 0));
        assert!(!check(&[r, e], 0));
        assert!(!check(&[e, eof(0, 1), r], 0));
        assert!(!check(&[e, r, r], 0));
        assert!(!check(&[eof(1, 0), root(1)], 1));
    }

    #[test]
    fn recovered_stylesheet_and_broken_trailers() {
        let t = Row {
            kind: CssNodeKind::Leaf(CssKind::BadUrl),
            ..root(7)
        };
        let n = Row {
            kind: CssNodeKind::Branch(CssBranch::Invalid),
            ..root(7)
        };
        let e = eof(7, 2);
        let r = root(7);
        assert!(check(&[t, n, e, r], 7));
        assert!(!check(&[t, n, e, r], 6));
        assert!(!check(&[t, n, eof(8, 2), root(8)], 8));
        assert!(!check(&[t, n, eof(7, 1), r], 7));
        assert!(!check(&[t, n, Row { start: 6, ..e }, r], 7));
        assert!(!check(&[t, n, e, Row { first: 1, ..r }], 7));
        assert!(!check(&[t, n, e, Row { start: 1, ..r }], 7));
        assert!(!check(&[t, n, e, root(6)], 7));
    }
}
