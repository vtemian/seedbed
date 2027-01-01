use crate::label_end;
use crate::tags::byte_is;

pub enum NameShape {
    Simple,
    Separator,
    Absolute,
    Relative,
    Qualified,
}

pub struct Name {
    pub shape: NameShape,
    pub stop: usize,
}

fn link(source: &[u8], pos: usize) -> Option<usize> {
    if byte_is(source, pos, 0, b'\\') {
        label_end(source, pos + 1)
    } else {
        None
    }
}

fn tail_end(source: &[u8], mut pos: usize) -> usize {
    while let Some(next) = link(source, pos) {
        pos = next;
    }
    pos
}

fn relative(source: &[u8], pos: usize, first: usize) -> bool {
    if first - pos != 9 {
        return false;
    }
    let mut i = 0;
    while i < 9 {
        if source[pos + i] | 32 != b"namespace"[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[must_use]
pub fn read_name(source: &[u8], pos: usize) -> Option<Name> {
    if let Some(first) = label_end(source, pos) {
        let stop = tail_end(source, first);
        let shape = if stop == first {
            NameShape::Simple
        } else if relative(source, pos, first) {
            NameShape::Relative
        } else {
            NameShape::Qualified
        };
        return Some(Name { shape, stop });
    }
    if !byte_is(source, pos, 0, b'\\') {
        return None;
    }
    let stop = tail_end(source, pos);
    if stop == pos {
        Some(Name {
            shape: NameShape::Separator,
            stop: pos + 1,
        })
    } else {
        Some(Name {
            shape: NameShape::Absolute,
            stop,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{NameShape, read_name};

    fn check(source: &[u8], pos: usize, expected: &NameShape, stop: usize) {
        let name = read_name(source, pos).unwrap();
        assert_eq!(name.stop, stop);
        assert_eq!(
            core::mem::discriminant(&name.shape),
            core::mem::discriminant(expected)
        );
    }

    #[test]
    fn namespace_prefix() {
        for mask in 0..512 {
            let mut source = *b"\\namespace\\Foo";
            for (i, b) in source[1..10].iter_mut().enumerate() {
                *b ^= u8::from(mask & (1 << i) != 0) << 5;
            }
            check(&source, 0, &NameShape::Absolute, 14);
            check(&source, 1, &NameShape::Relative, 14);
            check(&source[..10], 1, &NameShape::Simple, 10);
        }
        check(b":namespace2\\Foo", 1, &NameShape::Qualified, 15);
        for i in 0..9 {
            let mut source = *b"namespace\\X";
            source[i] = b'_';
            check(&source, 0, &NameShape::Qualified, 11);
        }
    }

    #[test]
    fn incomplete_segments() {
        check(b"\\", 0, &NameShape::Separator, 1);
        check(b"\\\\abc", 0, &NameShape::Separator, 1);
        check(b"abc\\\\def", 0, &NameShape::Simple, 3);
        check(b"A\\B\\9", 0, &NameShape::Qualified, 3);
        check(b"\\\xff\\B\\", 0, &NameShape::Absolute, 4);
        check(b"if\\echo\0", 0, &NameShape::Qualified, 7);
        assert!(read_name(b"9", 0).is_none());
        assert!(read_name(b"\\", 1).is_none());
        assert!(read_name(b"x", usize::MAX).is_none());
    }

    #[test]
    fn long_chain() {
        let source = b"\\A".repeat(100_000);
        check(&source, 0, &NameShape::Absolute, source.len());
        check(&source, 1, &NameShape::Qualified, source.len());
    }
}
