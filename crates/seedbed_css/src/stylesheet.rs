use crate::{Row, check, parse};
use alloc::vec::Vec;

#[must_use]
pub fn parse_checked(source: &[u8]) -> Option<Vec<Row>> {
    let rows = parse(source);
    if check(&rows, source.len()) {
        Some(rows)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{Vec, check, parse, parse_checked};
    use crate::CssNodeKind::{Branch, Leaf};
    use crate::{CssBranch as B, CssKind as K, tokenize};

    fn lossless(source: &[u8]) {
        let rows = parse_checked(source).unwrap();
        let raw = parse(source);
        assert!(check(&raw, source.len()));
        assert_eq!(rows.len(), raw.len());
        assert!(rows.len() <= 3 * source.len() + 2);
        let tokens = tokenize(source);
        let mut leaves = tokens.iter();
        let mut bytes = Vec::new();
        for (i, (r, other)) in rows.iter().zip(raw).enumerate() {
            assert!(r.kind == other.kind);
            assert_eq!(
                (r.start, r.stop, r.first),
                (other.start, other.stop, other.first)
            );
            if let Leaf(k) = r.kind {
                let t = leaves.next().unwrap();
                assert!(t.kind == k);
                assert_eq!((r.start, r.stop, r.first), (t.start, t.stop, i));
                bytes.extend_from_slice(&source[r.start..r.stop]);
            }
        }
        assert!(leaves.next().is_none());
        assert_eq!(bytes, source);
    }

    #[test]
    fn every_byte_pair_and_partial_input() {
        for pair in 0..=u16::MAX {
            lossless(&pair.to_be_bytes());
        }
        for src in [
            &b"a{p:\"bad\n;q:url(x y);z:"[..],
            b"@x {?; a{p: (x; y: [z; /*",
            b"\xef\xbb\xbf<!--\0\x80{--v:\xf0\x9f\x8c\xb1;z:url(\xed\xa0\x80 a);&:hover{}}-->",
            b"a{b:hover{} x:f(!important;[!important]);y:!important !important}",
            include_bytes!("../resources/style.css"),
        ] {
            for n in 0..=src.len() {
                lossless(&src[..n]);
            }
        }
    }

    #[test]
    fn resume_declarations_after_bad_tokens_and_close_at_eof() {
        let rows = parse_checked(b"a{p:\"bad\n;q:url(x y);z:").unwrap();
        let branches = rows.iter().filter_map(|r| match r.kind {
            Branch(k) => Some((k, r.start, r.stop)),
            Leaf(_) => None,
        });
        assert!(branches.eq([
            (B::Value, 4, 9),
            (B::Declaration, 2, 9),
            (B::Value, 12, 20),
            (B::Declaration, 10, 20),
            (B::Value, 23, 23),
            (B::Declaration, 21, 23),
            (B::Block, 1, 23),
            (B::QualifiedRule, 0, 23),
            (B::Stylesheet, 0, 23),
        ]));
        assert!(rows[4].kind == Leaf(K::BadString));
        assert!(rows[5].kind == Leaf(K::Whitespace));
        assert!(rows[11].kind == Leaf(K::BadUrl));
    }

    #[test]
    fn reject_corrupted_subtrees_in_a_recovered_file() {
        let mut rows = parse_checked(b"a{p:f([)]").unwrap();
        rows[9].first = 6;
        rows[9].start = rows[6].start;
        assert!(!check(&rows, 9));
    }
}
