use super::{FileKind, SourceFile, SourceType, module_syntax, parse_source_file};
use crate::parser::full::StageError;
use crate::parser::full::check_stack::{Issue, Limit};

pub enum Error {
    File(StageError),
    Capacity,
    Violation(Issue),
}

pub fn read(
    src: &[u8],
    kind: FileKind,
    default_type: SourceType,
    depth: usize,
    limit: usize,
) -> Result<SourceFile, Error> {
    let file = match parse_source_file(src, kind, default_type, depth) {
        Ok(file) => file,
        Err(error) => return Err(Error::File(error)),
    };
    match module_syntax::run(&file, limit) {
        Ok(None) => Ok(file),
        Ok(Some(issue)) => Err(Error::Violation(issue)),
        Err(Limit::Capacity) => Err(Error::Capacity),
    }
}

#[cfg(test)]
mod tests {
    use super::FileKind::{Js, Jsx, Mjs};
    use super::SourceType::{Module, Script};
    use super::{Error, StageError, module_syntax, read};
    use crate::full::{self, Kind};
    use crate::{LexError, ParseError};

    #[test]
    fn parse_failures_precede_later_violations() {
        let error = read(b"import type X from 'm';}", Js, Module, 128, 0);
        assert!(matches!(
            error,
            Err(Error::File(StageError::Parse(ParseError::SyntaxError {
                offset: 23
            })))
        ));
        let error = read(b"import type X from 'm'\xff", Jsx, Module, 0, 0);
        assert!(matches!(
            error,
            Err(Error::File(StageError::Parse(ParseError::Lexical(
                LexError::InvalidUtf8 { offset: 22 }
            ))))
        ));
    }

    #[test]
    fn type_only_import_has_a_complete_range() {
        let src = b"import type X from 'm'";
        for kind in [Js, Jsx, Mjs] {
            let Err(Error::Violation(issue)) = read(src, kind, Module, 128, 3) else {
                panic!("expected the type-only import")
            };
            assert_eq!(issue.priority, module_syntax::IMPORT_TYPE);
            assert_eq!((issue.span.start, issue.span.stop), (0, src.len()));
            assert!(matches!(
                read(src, kind, Module, 128, 2),
                Err(Error::Capacity)
            ));
            assert!(matches!(
                read(src, kind, Module, 0, 3),
                Err(Error::File(StageError::Parse(ParseError::Exhausted)))
            ));
        }
        for kind in [full::FileKind::Ts, full::FileKind::Tsx] {
            assert!(full::checked::read(src, kind, 128, 128).is_ok());
        }
    }

    #[test]
    fn a_value_import_preserves_the_file_and_trace() {
        let src = b"import type from 'm'";
        let Ok(file) = read(src, Mjs, Script, 128, 3) else {
            panic!("expected the binding named type")
        };
        assert!(matches!(file.kind(), Mjs));
        assert!(matches!(file.source_type(), Module));
        let id = file.statements().values[0];
        assert!(matches!(
            file.node(id).unwrap().kind,
            Kind::ImportDeclaration(..)
        ));
        assert_eq!(file.trace().checkpoint(), 5);
        assert_eq!(file.eof().start, src.len());
    }
}
