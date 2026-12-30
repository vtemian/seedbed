use super::{FileKind, SourceType, probe_incremental};
use crate::error::ParseError;
use crate::parser::full::{Context, Items, Node, NodeId, Parser, Request, StageError, Value};
use crate::parser::rule::{ItemsRule, Rule};
use crate::scanner::scan;
use crate::scanner::utf8::validate_utf8;
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use crate::trace::Trace;

pub struct SourceFile {
    source_kind: FileKind,
    goal: SourceType,
    range: Span,
    list: Items,
    last: Span,
    parser: Parser,
}

impl SourceFile {
    #[must_use]
    pub fn kind(&self) -> FileKind {
        self.source_kind
    }

    #[must_use]
    pub fn source_type(&self) -> SourceType {
        self.goal
    }

    #[must_use]
    pub fn span(&self) -> Span {
        self.range
    }

    #[must_use]
    pub fn statements(&self) -> &Items {
        &self.list
    }

    #[must_use]
    pub fn eof(&self) -> Span {
        self.last
    }

    #[must_use]
    pub fn state(&self) -> &Parser {
        &self.parser
    }

    #[must_use]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.parser.node(id)
    }

    #[must_use]
    pub fn trace(&self) -> &Trace {
        &self.parser.log
    }
}

fn finish(
    src: &[u8],
    kind: FileKind,
    goal: SourceType,
    list: Items,
    mut state: Parser,
) -> Result<SourceFile, StageError> {
    let word = match scan(src, list.span.stop, Goal::Normal, state.mode) {
        Ok(word) => word,
        Err(e) => return Err(StageError::Parse(ParseError::Lexical(e))),
    };
    let eof = word.span;
    if word.kind != TokenKind::Eof {
        return Err(StageError::Parse(ParseError::SyntaxError {
            offset: eof.start,
        }));
    }
    if let Err(e) = state.log.push(word) {
        return Err(StageError::Parse(e));
    }
    Ok(SourceFile {
        source_kind: kind,
        goal,
        range: Span {
            start: 0,
            stop: src.len(),
        },
        list,
        last: eof,
        parser: state,
    })
}

pub fn parse_source_file(
    src: &[u8],
    kind: FileKind,
    default_type: SourceType,
    depth: usize,
) -> Result<SourceFile, StageError> {
    if let Err(e) = validate_utf8(src, 0) {
        return Err(StageError::Parse(ParseError::Lexical(e)));
    }
    let goal = kind.source_type(default_type);
    let mut state = Parser::empty(kind.scanner_mode());
    let mut context = Context::root();
    context.await_context = matches!(goal, SourceType::Module);
    let request = Request {
        pos: 0,
        depth,
        context,
    };
    let rule = Rule::Items(ItemsRule::File);
    match probe_incremental(src, &mut state, request, rule, goal) {
        Ok(Value::Items(list)) => finish(src, kind, goal, list, state),
        Ok(
            Value::At(..)
            | Value::Node(_)
            | Value::Delimited(..)
            | Value::Access(_)
            | Value::Chain(_)
            | Value::Terminator(_),
        )
        | Err(StageError::Parse(ParseError::Miss)) => {
            Err(StageError::Parse(ParseError::SyntaxError { offset: 0 }))
        }
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::FileKind::{Cjs, Js, Jsx, Mjs};
    use super::SourceType::{Module, Script};
    use super::{FileKind, SourceFile, SourceType, parse_source_file};
    use crate::full::{Kind, StageError};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

    fn read(src: &str, kind: FileKind, goal: SourceType) -> SourceFile {
        let Ok(file) = parse_source_file(src.as_bytes(), kind, goal, 128) else {
            panic!("expected a raw tree for {src}")
        };
        assert_eq!((file.span().start, file.span().stop), (0, src.len()));
        assert_eq!((file.eof().start, file.eof().stop), (src.len(), src.len()));
        let trace = file.trace();
        let eof = trace.token(trace.checkpoint() - 1).unwrap();
        assert!(matches!(eof.kind, TokenKind::Eof));
        assert!(matches!(eof.goal, Goal::Normal));
        assert_eq!((eof.span.start, eof.span.stop), (src.len(), src.len()));
        file
    }

    fn expression(file: &SourceFile) -> &Kind {
        let first = file.statements().values[0];
        let Kind::ExpressionStatement(id) = file.node(first).unwrap().kind else {
            panic!("expected an expression statement")
        };
        &file.node(id).unwrap().kind
    }

    #[test]
    fn eof_keeps_trailing_trivia_outside_the_list() {
        for src in ["", "/*π*/\r\n"] {
            let file = read(src, Jsx, Module);
            assert!(file.statements().values.is_empty());
            assert_eq!(file.statements().span.stop, 0);
            assert_eq!(file.trace().checkpoint(), 1);
        }
        let file = read("π;//π", Js, Script);
        assert_eq!(file.statements().span.stop, 3);
        let eof = file.trace().token(2).unwrap();
        assert_eq!(eof.leading[0].span.start, 3);
        assert_eq!(eof.leading[0].span.stop, 7);
    }

    #[test]
    fn validation_precedes_depth_and_eof_requires_the_entire_input() {
        assert!(matches!(
            parse_source_file(b"}\xff", Js, Module, 0),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::InvalidUtf8 { offset: 1 }
            )))
        ));
        assert!(matches!(
            parse_source_file(b"", Js, Script, 0),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        for (src, offset) in [("x;  }", 4), ("  /*a*/ }", 8), ("const 𐐀: T = 1", 11)] {
            let result = parse_source_file(src.as_bytes(), Js, Script, 128);
            assert!(
                matches!(result, Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset)
            );
        }
    }

    #[test]
    fn await_selects_regex_or_division_without_a_reparse() {
        for (kind, goal) in [(Mjs, Script), (Js, Module), (Jsx, Module)] {
            let file = read("await /x/g", kind, goal);
            assert!(matches!(file.source_type(), Module));
            let Kind::AwaitExpression(id) = expression(&file) else {
                panic!("expected await")
            };
            assert!(matches!(
                file.node(*id).unwrap().kind,
                Kind::RegularExpressionLiteral
            ));
            assert_eq!(file.trace().checkpoint(), 3);
            let regex = file.trace().token(1).unwrap();
            assert!(matches!(regex.goal, Goal::Regex));
            assert_eq!((regex.span.start, regex.span.stop), (6, 10));
        }
        for (kind, goal) in [(Cjs, Module), (Js, Script), (Jsx, Script)] {
            let file = read("await /x/g; export {}", kind, goal);
            assert!(matches!(file.source_type(), Script));
            assert!(matches!(expression(&file), Kind::BinaryExpression(..)));
            assert_eq!(file.trace().checkpoint(), 10);
            for i in [1, 3] {
                let slash = file.trace().token(i).unwrap();
                assert!(matches!(slash.kind, TokenKind::Slash));
                assert!(matches!(slash.goal, Goal::Normal));
            }
        }
    }

    #[test]
    fn only_jsx_opens_tags_and_both_modes_compare() {
        let file = read("<A/>", Jsx, Script);
        assert!(matches!(file.kind(), Jsx));
        assert!(matches!(file.state().mode, Mode::Tsx));
        assert!(matches!(expression(&file), Kind::JsxSelfClosingElement(..)));
        for kind in [Js, Mjs, Cjs] {
            assert!(matches!(
                parse_source_file(b"<A/>", kind, Module, 128),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 0 }))
            ));
        }
        for kind in [Js, Jsx, Mjs, Cjs] {
            let file = read("f<T>(x)", kind, Module);
            assert!(matches!(expression(&file), Kind::BinaryExpression(..)));
            assert_eq!(file.trace().checkpoint(), 8);
        }
    }
}
