use alloc::vec::Vec;

use super::{Context, Parsed, Parser, Request, StageError, Value, probe_incremental};
use crate::error::ParseError;
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::scanner::utf8::validate_utf8;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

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

pub(super) fn request(kind: FileKind, pos: usize, depth: usize, retry: bool) -> Request {
    let ambient = kind.ambient();
    let mut context = Context::root();
    context.ambient = ambient;
    context.await_context = retry && !ambient;
    Request {
        pos,
        depth,
        context,
    }
}

pub(super) fn element(src: &[u8], state: &mut Parser, q: Request) -> Result<Parsed, StageError> {
    let saved = state.log.checkpoint();
    let target = Rule::Node(NodeRule::StatementListItem);
    match probe_incremental(src, state, q, target) {
        Ok(Value::Node(item)) => Ok(item),
        Ok(
            Value::At(..)
            | Value::Items(_)
            | Value::Delimited(..)
            | Value::Access(_)
            | Value::Chain(_)
            | Value::Terminator(_),
        ) => Err(StageError::Parse(ParseError::Miss)),
        Err(error) => {
            state.log.rewind(saved);
            Err(error)
        }
    }
}

fn retryable(reason: ParseError) -> bool {
    match reason {
        ParseError::Miss | ParseError::SyntaxError { .. } | ParseError::Lexical(_) => true,
        ParseError::Exhausted | ParseError::TooLarge => false,
    }
}

fn retry(
    src: &[u8],
    state: &mut Parser,
    q: Request,
    reason: ParseError,
) -> Result<(Parsed, Option<ParseError>), StageError> {
    match element(src, state, q) {
        Ok(item) => Ok((item, Some(reason))),
        Err(StageError::Pending(target)) => Err(StageError::Pending(target)),
        Err(StageError::Parse(next)) => {
            if retryable(next) {
                Err(StageError::Parse(reason))
            } else {
                Err(StageError::Parse(next))
            }
        }
    }
}

fn first(
    src: &[u8],
    state: &mut Parser,
    kind: FileKind,
    pos: usize,
    depth: usize,
) -> Result<(Parsed, Option<ParseError>), StageError> {
    let q = request(kind, pos, depth, false);
    match element(src, state, q) {
        Ok(item) => Ok((item, None)),
        Err(StageError::Pending(target)) => Err(StageError::Pending(target)),
        Err(StageError::Parse(reason)) => {
            if !retryable(reason) {
                return Err(StageError::Parse(reason));
            }
            if kind.ambient() {
                return Err(StageError::Parse(reason));
            }
            retry(src, state, request(kind, pos, depth, true), reason)
        }
    }
}

pub(super) fn at_token(why: ParseError, offset: usize) -> ParseError {
    match why {
        ParseError::Miss => ParseError::SyntaxError { offset },
        ParseError::SyntaxError { .. }
        | ParseError::Lexical(_)
        | ParseError::Exhausted
        | ParseError::TooLarge => why,
    }
}

fn remember(
    prior: Option<ParseError>,
    current: Option<ParseError>,
    offset: usize,
) -> Option<ParseError> {
    match (prior, current) {
        (None, Some(error)) => Some(at_token(error, offset)),
        (Some(_), _) | (None, None) => prior,
    }
}

fn failure(prior: Option<ParseError>, error: StageError, offset: usize) -> StageError {
    match error {
        StageError::Pending(_) => error,
        StageError::Parse(why) => {
            if !retryable(why) {
                return error;
            }
            match prior {
                Some(first) => StageError::Parse(first),
                None => StageError::Parse(at_token(why, offset)),
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Cursor {
    pos: usize,
    prior: Option<ParseError>,
}

enum Next {
    More(FirstElement, Cursor),
    End(Span),
}

fn advance(
    src: &[u8],
    state: &mut Parser,
    kind: FileKind,
    depth: usize,
    cursor: Cursor,
) -> Result<Next, StageError> {
    let head = match scan(src, cursor.pos, Goal::Normal, state.mode) {
        Ok(head) => head,
        Err(e) => {
            let error = StageError::Parse(ParseError::Lexical(e));
            return Err(failure(cursor.prior, error, cursor.pos));
        }
    };
    let span = head.span;
    if head.kind == TokenKind::Eof {
        return match state.log.push(head) {
            Ok(()) => Ok(Next::End(span)),
            Err(e) => Err(StageError::Parse(e)),
        };
    }
    let start = state.log.checkpoint();
    let (item, diagnostic) = match first(src, state, kind, cursor.pos, depth) {
        Ok(hit) => hit,
        Err(e) => return Err(failure(cursor.prior, e, span.start)),
    };
    state.log.seal();
    let tokens = Span {
        start,
        stop: state.log.checkpoint(),
    };
    let entry = FirstElement {
        start: cursor.pos,
        item,
        tokens,
        diagnostic,
    };
    let next = Cursor {
        pos: item.span.stop,
        prior: remember(cursor.prior, diagnostic, span.start),
    };
    Ok(Next::More(entry, next))
}

fn gather(
    src: &[u8],
    kind: FileKind,
    depth: usize,
    state: &mut Parser,
) -> Result<(Vec<FirstElement>, usize, Span), StageError> {
    let mut cursor = Cursor {
        pos: 0,
        prior: None,
    };
    let mut entries = Vec::new();
    loop {
        match advance(src, state, kind, depth, cursor) {
            Ok(Next::More(entry, next)) => {
                entries.push(entry);
                cursor = next;
            }
            Ok(Next::End(eof)) => return Ok((entries, cursor.pos, eof)),
            Err(error) => return Err(error),
        }
    }
}

pub fn first_pass(src: &[u8], kind: FileKind, depth: usize) -> Result<FirstPass, StageError> {
    if let Err(e) = validate_utf8(src, 0) {
        return Err(StageError::Parse(ParseError::Lexical(e)));
    }
    let mut state = Parser::empty(kind.mode());
    let (entries, stop, eof) = gather(src, kind, depth, &mut state)?;
    Ok(FirstPass {
        kind,
        state,
        entries,
        stop,
        eof,
    })
}

#[cfg(test)]
mod tests {
    use super::{FileKind, FirstPass, StageError, element, first_pass, request};
    use crate::full::{Kind, Parser};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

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

    fn read(src: &str, kind: FileKind) -> FirstPass {
        let Ok(pass) = first_pass(src.as_bytes(), kind, 64) else {
            panic!("expected first pass of {src}");
        };
        pass
    }

    #[test]
    fn eof_reads_trivia_without_spending_statement_depth() {
        for src in ["", "  /*π*/\r\n", "// no statements"] {
            let Ok(pass) = first_pass(src.as_bytes(), FileKind::Tsx, 0) else {
                panic!("expected eof");
            };
            assert_eq!(pass.stop, 0);
            assert!(pass.entries.is_empty());
            assert_eq!((pass.eof.start, pass.eof.stop), (src.len(), src.len()));
            assert_eq!(pass.state.log.checkpoint(), 1);
            let token = pass.state.log.token(0).unwrap();
            assert!(matches!(token.kind, TokenKind::Eof));
            assert!(matches!(token.goal, Goal::Normal));
            assert_eq!(token.leading.is_empty(), src.is_empty());
        }
    }

    #[test]
    fn only_committed_heads_suffixes_and_import_types_set_marks() {
        let src = "f.x!; type T = import('m').N; type U = typeof import('m');";
        for kind in [FileKind::Ts, FileKind::Tsx] {
            let pass = read(src, kind);
            let [call, plain, prefixed] = pass.entries.as_slice() else {
                panic!("expected three statements");
            };
            let log = &pass.state.log;
            assert_eq!(call.tokens.stop, 5);
            for i in 0..log.checkpoint() {
                let slot = log.slot(i).unwrap();
                assert_eq!(slot.left, i == 0 || i == 2 || i == 3);
                assert_eq!(
                    slot.imported,
                    i + 2 == plain.tokens.stop || i + 2 == prefixed.tokens.stop
                );
                assert_eq!(
                    slot.boundary,
                    i + 1 == call.tokens.stop
                        || i + 1 == plain.tokens.stop
                        || i + 1 == prefixed.tokens.stop
                );
            }
        }
    }

    #[test]
    fn byte_ranges_and_token_indices_are_distinct() {
        let src = " /*π*/ ;\n debugger; /*end*/";
        let pass = read(src, FileKind::Ts);
        let [a, b] = pass.entries.as_slice() else {
            panic!("expected two statements");
        };
        assert_eq!((a.start, a.item.span.start, a.item.span.stop), (0, 8, 9));
        assert_eq!((b.start, b.item.span.start, b.item.span.stop), (9, 11, 20));
        assert_eq!((a.tokens.start, a.tokens.stop), (0, 1));
        assert_eq!((b.tokens.start, b.tokens.stop), (1, 3));
        assert!(a.diagnostic.is_none() && b.diagnostic.is_none());
        assert_eq!(pass.stop, b.item.span.stop);
        assert_eq!(pass.eof.start, src.len());
        assert_eq!(pass.state.log.checkpoint(), 4);
    }

    #[test]
    fn await_retry_records_the_original_failure_and_only_the_replacement_tokens() {
        let src = "await /x/; ;";
        for kind in [FileKind::Ts, FileKind::Tsx, FileKind::Mts, FileKind::Cts] {
            let pass = read(src, kind);
            let [a, b] = pass.entries.as_slice() else {
                panic!("expected two entries");
            };
            assert_eq!((a.start, a.item.span.stop, b.start), (0, 10, 10));
            assert_eq!((a.tokens.start, a.tokens.stop), (0, 3));
            assert_eq!((b.tokens.start, b.tokens.stop), (3, 4));
            assert!(matches!(
                a.diagnostic,
                Some(ParseError::SyntaxError { offset: 9 })
            ));
            assert!(b.diagnostic.is_none());
            let item = pass.state.node(a.item.id).unwrap();
            assert!(item.context.await_context);
            assert!(!pass.state.node(b.item.id).unwrap().context.await_context);
            let Kind::ExpressionStatement(id) = item.kind else {
                panic!("expected expression");
            };
            assert!(matches!(
                pass.state.node(id).unwrap().kind,
                Kind::AwaitExpression(_)
            ));
            let regex = pass.state.log.token(1).unwrap();
            assert!(matches!(regex.kind, TokenKind::Regex));
            assert!(matches!(regex.goal, Goal::Regex));
            assert_eq!(pass.state.log.checkpoint(), 5);
        }
        for kind in [FileKind::Dts, FileKind::Dmts, FileKind::Dcts] {
            assert!(matches!(
                first_pass(src.as_bytes(), kind, 64),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 9 }))
            ));
        }
    }

    #[test]
    fn ordinary_success_does_not_trigger_a_provisional_retry() {
        let pass = read("await\nx;y;", FileKind::Tsx);
        assert_eq!(pass.entries.len(), 3);
        assert_eq!(pass.entries[0].item.span.stop, 5);
        assert_eq!(pass.entries[1].start, 5);
        for row in &pass.entries {
            assert!(row.diagnostic.is_none());
            assert!(!pass.state.node(row.item.id).unwrap().context.await_context);
        }
    }

    #[test]
    fn the_first_diagnostic_wins_after_multiple_retries() {
        for src in ["await /x/; }", "await /x/; await /y/; /*"] {
            assert!(matches!(
                first_pass(src.as_bytes(), FileKind::Ts, 64),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 9 }))
            ));
        }
        assert!(matches!(
            first_pass(b"; /*x*/ }", FileKind::Ts, 64),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
        ));
    }

    #[test]
    fn validation_precedes_lookahead_and_only_statements_consume_depth() {
        assert!(matches!(
            first_pass(b"} \xff", FileKind::Ts, 0),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::InvalidUtf8 { offset: 2 }
            )))
        ));
        assert!(matches!(
            first_pass(b";", FileKind::Ts, 2),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(first_pass(b";;", FileKind::Ts, 3).is_ok());
    }

    #[test]
    fn an_element_failure_restores_the_original_live_prefix() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"; await /x/;";
        assert!(element(src, &mut state, request(FileKind::Ts, 0, 64, false)).is_ok());
        assert!(matches!(
            element(src, &mut state, request(FileKind::Ts, 1, 64, false)),
            Err(StageError::Parse(ParseError::SyntaxError { .. }))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(state.log.token(1).is_none());
        assert!(element(src, &mut state, request(FileKind::Ts, 1, 64, true)).is_ok());
        assert_eq!(state.log.checkpoint(), 4);
    }
}
