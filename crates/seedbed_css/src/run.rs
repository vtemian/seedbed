use crate::escape::whitespace;
use crate::identifier::{name_start, peek, valid_escape};
use crate::{Scalar, read_escaped};

#[derive(Clone, Copy)]
pub enum CssRun {
    Name,
    Digits,
    Spaces,
}

pub(crate) fn digit(c: u32) -> bool {
    matches!(c, 48..=57)
}

fn name_code(c: u32) -> bool {
    c == 45 || digit(c) || name_start(c)
}

pub(crate) fn run_point(source: &[u8], pos: usize, kind: CssRun) -> Option<Scalar> {
    let s = peek(source, pos);
    let accept = match kind {
        CssRun::Digits => digit(s.value),
        CssRun::Spaces => whitespace(s.value),
        CssRun::Name => {
            if name_code(s.value) {
                return Some(s);
            }
            if valid_escape(source, s) {
                return Some(read_escaped(source, s.next));
            }
            return None;
        }
    };
    if accept { Some(s) } else { None }
}

#[must_use]
pub fn run_end(source: &[u8], mut pos: usize, kind: CssRun) -> usize {
    while let Some(s) = run_point(source, pos, kind) {
        pos = s.next;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{CssRun, run_end};

    #[test]
    fn names_consume_only_valid_escapes() {
        assert_eq!(run_end(b"-1\\:a\\32\r\nb.", 0, CssRun::Name), 11);
        assert_eq!(run_end(b"a\0\xc3\xa9\xc2\xa0", 0, CssRun::Name), 4);
        assert_eq!(run_end(b"#x\\\n", 1, CssRun::Name), 2);
        assert_eq!(run_end(b"x\\", 0, CssRun::Name), 2);
        assert_eq!(run_end(b"x\xff!", 0, CssRun::Name), 2);
    }

    #[test]
    fn maximal_runs() {
        assert_eq!(run_end(b"+019.5", 1, CssRun::Digits), 4);
        assert_eq!(run_end(b" \r\n\t\x0c\x0b", 0, CssRun::Spaces), 5);
        for kind in [CssRun::Name, CssRun::Digits, CssRun::Spaces] {
            assert_eq!(run_end(b"!", 0, kind), 0);
            assert_eq!(run_end(b"", usize::MAX, kind), usize::MAX);
        }
    }
}
