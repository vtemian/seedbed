use crate::CssRun;
use crate::run::run_point;
use alloc::vec::Vec;

fn same_name(source: &[u8], mut pos: usize, stop: usize, word: &[u32]) -> bool {
    let mut i = 0;
    while i < word.len() {
        if pos >= stop {
            return false;
        }
        let Some(s) = run_point(source, pos, CssRun::Name) else {
            return false;
        };
        if s.value != word[i] {
            return false;
        }
        pos = s.next;
        i += 1;
    }
    pos == stop
}

#[must_use]
pub fn namespace_bound(source: &[u8], start: usize, stop: usize, names: &[Vec<u32>]) -> bool {
    if start >= stop {
        return false;
    }
    let mut i = 0;
    while i < names.len() {
        if same_name(source, start, stop, &names[i]) {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::namespace_bound;
    use alloc::vec;
    use alloc::vec::Vec;

    fn codes(s: &str) -> Vec<u32> {
        s.chars().map(u32::from).collect()
    }

    #[test]
    fn case_sensitive_decoded_bindings() {
        let names = [codes("xlink"), codes("svg"), codes("é"), codes("�")];
        for text in ["svg", "\\73 vg", "s\\000076\r\ng", "é", "\\E9", "\\0 "] {
            assert!(namespace_bound(text.as_bytes(), 0, text.len(), &names));
        }
        for text in ["SVG", "sv", "svg2", "\\53 vg", "É", "e\u{301}", "svg|a"] {
            assert!(!namespace_bound(text.as_bytes(), 0, text.len(), &names));
        }
        assert!(namespace_bound(b"[xlink|href]", 1, 6, &names));
        assert!(namespace_bound(b"\xff", 0, 1, &names));
    }

    #[test]
    fn require_a_complete_nonempty_span() {
        let names = [vec![], codes("s")];
        assert!(!namespace_bound(b"s", 0, 1, &[]));
        assert!(!namespace_bound(b"", 0, 0, &names));
        assert!(!namespace_bound(b"s", 1, 0, &names));
        assert!(!namespace_bound(b"s", 0, usize::MAX, &names));
        assert!(!namespace_bound(b"\\73 vg", 0, 3, &names));
        assert!(namespace_bound(b"\\73 vg", 0, 4, &names));
        assert!(namespace_bound(b"\\73", 0, 3, &names));
    }
}
