use alloc::vec::Vec;

use super::{Parsed, Parser};
use crate::error::ParseError;
use crate::text::Span;
use crate::token::Mode;

#[derive(Clone, Copy)]
pub enum FileKind {
    Ts,
    Tsx,
    Mts,
    Cts,
    Dts,
    Dmts,
    Dcts,
}

impl FileKind {
    #[must_use]
    pub fn mode(self) -> Mode {
        match self {
            Self::Tsx => Mode::Tsx,
            Self::Ts | Self::Mts | Self::Cts | Self::Dts | Self::Dmts | Self::Dcts => Mode::Ts,
        }
    }

    #[must_use]
    pub fn ambient(self) -> bool {
        matches!(self, Self::Dts | Self::Dmts | Self::Dcts)
    }
}

#[derive(Clone, Copy)]
pub struct FirstElement {
    pub start: usize,
    pub item: Parsed,
    pub tokens: Span,
    pub diagnostic: Option<ParseError>,
}

pub struct FirstPass {
    pub kind: FileKind,
    pub state: Parser,
    pub entries: Vec<FirstElement>,
    pub stop: usize,
    pub eof: Span,
}

#[cfg(test)]
mod tests {
    use super::{FileKind, Mode};

    #[test]
    fn only_tsx_enables_jsx_and_only_declaration_files_are_ambient() {
        assert!(matches!(FileKind::Tsx.mode(), Mode::Tsx));
        assert!(!FileKind::Tsx.ambient());
        for kind in [FileKind::Ts, FileKind::Mts, FileKind::Cts] {
            assert!(matches!(kind.mode(), Mode::Ts));
            assert!(!kind.ambient());
        }
        for kind in [FileKind::Dts, FileKind::Dmts, FileKind::Dcts] {
            assert!(matches!(kind.mode(), Mode::Ts));
            assert!(kind.ambient());
        }
    }
}
