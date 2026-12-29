use super::file_name::{basename, suffix};
use super::file_text::{Glyph, units};
use crate::scanner::utf8::validate_utf8;
use crate::text::Span;
use crate::token::Mode;

#[derive(Clone, Copy)]
pub enum SourceType {
    Script,
    Module,
}

#[derive(Clone, Copy)]
pub enum FileKind {
    Js,
    Mjs,
    Cjs,
    Jsx,
}

impl FileKind {
    #[must_use]
    pub fn source_type(self, default_type: SourceType) -> SourceType {
        match self {
            Self::Js | Self::Jsx => default_type,
            Self::Mjs => SourceType::Module,
            Self::Cjs => SourceType::Script,
        }
    }

    #[must_use]
    pub fn scanner_mode(self) -> Mode {
        match self {
            Self::Jsx => Mode::Tsx,
            Self::Js | Self::Mjs | Self::Cjs => Mode::Ts,
        }
    }
}

fn classify(path: &[Glyph]) -> Option<FileKind> {
    let base = basename(path);
    if suffix(base, b".js") {
        Some(FileKind::Js)
    } else if suffix(base, b".mjs") {
        Some(FileKind::Mjs)
    } else if suffix(base, b".cjs") {
        Some(FileKind::Cjs)
    } else if suffix(base, b".jsx") {
        Some(FileKind::Jsx)
    } else {
        None
    }
}

#[must_use]
pub fn of_name(path: &[u8]) -> Option<FileKind> {
    let Ok(()) = validate_utf8(path, 0) else {
        return None;
    };
    let range = Span {
        start: 0,
        stop: path.len(),
    };
    classify(&units(path, range, true))
}

#[cfg(test)]
mod tests {
    use super::SourceType::{Module, Script};
    use super::{FileKind, Mode, of_name};
    use crate::full::file_name;

    #[test]
    fn javascript_and_typescript_paths_are_disjoint() {
        assert!(matches!(of_name("lib/π.js".as_bytes()), Some(FileKind::Js)));
        assert!(matches!(of_name(b"dir.ts\\main.mjs"), Some(FileKind::Mjs)));
        assert!(matches!(of_name(b".cjs"), Some(FileKind::Cjs)));
        assert!(matches!(of_name("𐐀.jsx".as_bytes()), Some(FileKind::Jsx)));
        for path in ["a.js", "a.mjs", "a.cjs", "a.jsx"] {
            assert!(file_name::of_name(path.as_bytes()).is_none());
        }
        for path in [
            "a.ts", "a.mts", "a.cts", "a.tsx", "a.d.ts", "a.d.mts", "a.d.cts",
        ] {
            assert!(of_name(path.as_bytes()).is_none());
            assert!(file_name::of_name(path.as_bytes()).is_some());
        }
        for path in ["", "js", "a.JS", "a.js/", "a.jsx\\", "a.js?x", "a.js.bak"] {
            assert!(of_name(path.as_bytes()).is_none());
        }
        assert!(of_name(b"\xff.js").is_none());
        assert!(of_name(b"file.js\xc0\x80").is_none());
    }

    #[test]
    fn module_selection_and_jsx_are_independent() {
        for default in [Script, Module] {
            assert!(matches!(FileKind::Mjs.source_type(default), Module));
            assert!(matches!(FileKind::Cjs.source_type(default), Script));
        }
        for kind in [FileKind::Js, FileKind::Jsx] {
            assert!(matches!(kind.source_type(Script), Script));
            assert!(matches!(kind.source_type(Module), Module));
        }
        for kind in [FileKind::Js, FileKind::Mjs, FileKind::Cjs] {
            assert!(matches!(kind.scanner_mode(), Mode::Ts));
        }
        assert!(matches!(FileKind::Jsx.scanner_mode(), Mode::Tsx));
    }
}
