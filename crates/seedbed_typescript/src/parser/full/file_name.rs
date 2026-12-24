use super::file::FileKind;
use super::file_text::{Glyph, drop_units, prefix, split, units, word};
use crate::scanner::utf8::validate_utf8;
use crate::text::Span;

fn boundary(path: &[Glyph]) -> usize {
    let mut stop = path.len();
    while stop > 0 {
        let i = stop - 1;
        if path[i].code == 47 {
            break;
        }
        stop = i;
    }
    stop
}

fn basename(path: &[Glyph]) -> &[Glyph] {
    drop_units(path, boundary(path))
}

fn suffix(base: &[Glyph], key: &[u8]) -> bool {
    if base.len() < key.len() {
        return false;
    }
    word(drop_units(base, base.len() - key.len()), key, false)
}

fn declaration(mut base: &[Glyph]) -> bool {
    while let Some((_, tail)) = split(base) {
        if prefix(base, b".d.", false) {
            return true;
        }
        base = tail;
    }
    false
}

fn slash(mut path: &[Glyph]) -> bool {
    while let Some((head, tail)) = split(path) {
        if head.code == 47 {
            return true;
        }
        path = tail;
    }
    false
}

fn authority(mut path: &[Glyph]) -> bool {
    while let Some((_, tail)) = split(path) {
        if prefix(path, b"://", false) {
            return !slash(drop_units(path, 3));
        }
        path = tail;
    }
    false
}

fn root(path: &[Glyph]) -> bool {
    let Some((head, tail)) = split(path) else {
        return false;
    };
    if head.code == 47 {
        return prefix(tail, b"/", false) && !slash(drop_units(tail, 1));
    }
    if matches!(head.code, 65..=90 | 97..=122) && prefix(tail, b":/", false) {
        return false;
    }
    authority(path)
}

fn classify(path: &[Glyph]) -> Option<FileKind> {
    let base = basename(path);
    if suffix(base, b".d.mts") {
        Some(FileKind::Dmts)
    } else if suffix(base, b".d.cts") {
        Some(FileKind::Dcts)
    } else if suffix(base, b".d.ts") {
        Some(FileKind::Dts)
    } else if suffix(base, b".ts") {
        if declaration(base) && !root(path) {
            Some(FileKind::Dts)
        } else {
            Some(FileKind::Ts)
        }
    } else if suffix(base, b".tsx") {
        Some(FileKind::Tsx)
    } else if suffix(base, b".mts") {
        Some(FileKind::Mts)
    } else if suffix(base, b".cts") {
        Some(FileKind::Cts)
    } else {
        None
    }
}

#[must_use]
pub fn of_name(path: &[u8]) -> Option<FileKind> {
    match validate_utf8(path, 0) {
        Err(_) => None,
        Ok(()) => {
            let range = Span {
                start: 0,
                stop: path.len(),
            };
            let chars = units(path, range, true);
            classify(&chars)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{FileKind, of_name};

    #[test]
    fn supported_suffixes_respect_case_and_both_separators() {
        assert!(matches!(of_name("π.ts".as_bytes()), Some(FileKind::Ts)));
        assert!(matches!(of_name(b"dir.d.ts\\a.d.tsx"), Some(FileKind::Tsx)));
        assert!(matches!(of_name(b"a.d.css.mts"), Some(FileKind::Mts)));
        assert!(matches!(of_name(b"dir/.cts"), Some(FileKind::Cts)));
        assert!(matches!(of_name(b".d.ts"), Some(FileKind::Dts)));
        assert!(matches!(of_name(b".d.mts"), Some(FileKind::Dmts)));
        assert!(matches!(of_name(b"a.d.cts"), Some(FileKind::Dcts)));
        for path in ["a.ts/", "d.ts.bak", "A.TS", ".jsx", "", "a.ts?x"] {
            assert!(of_name(path.as_bytes()).is_none());
        }
        assert!(of_name(b"file.ts\xff").is_none());
    }

    #[test]
    fn declaration_marker_is_local_to_a_real_basename() {
        for path in [
            "a.d.css\\x.ts",
            "//host.d.a.ts",
            "file://host.d.π.ts",
            "\\\\x.d.a.ts",
        ] {
            assert!(matches!(of_name(path.as_bytes()), Some(FileKind::Ts)));
        }
        for path in [
            "a.d.π.ts",
            "C://host.d.a.ts",
            "//host.d.ts",
            "//x/y.d.css.ts",
        ] {
            assert!(matches!(of_name(path.as_bytes()), Some(FileKind::Dts)));
        }
    }
}
