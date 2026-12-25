use super::import_token::{Mode, take};
use super::{Frame, Step, failed, import_attributes};
use crate::error::ParseError;
use crate::parser::dispatch::Value;
use crate::parser::full::{Parser, Request};
use crate::parser::named::read_export_string;
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

fn block(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    (saved, assertion): (usize, bool),
    keyword: Span,
) -> Step {
    let left = match take(
        src,
        state,
        keyword.stop,
        TokenKind::LeftBrace,
        Mode::Required,
    ) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let span = Span {
        start: keyword.start,
        stop: left.stop,
    };
    import_attributes::contents(src, state, q, (saved, assertion), span)
}

pub(super) fn assertion(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match take(
        src,
        state,
        q.pos,
        TokenKind::KwAssert,
        Mode::Word(q.context),
    ) {
        Ok(span) => block(src, state, q, (saved, true), span),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match take(src, state, q.pos, TokenKind::KwWith, Mode::Word(q.context)) {
        Ok(span) => block(src, state, q, (saved, false), span),
        Err(ParseError::Miss) => Step::Call(Rule::Node(NodeRule::AssertClause), q, Frame::Forward),
        Err(e) => failed(e),
    }
}

pub(super) fn specifier(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match read_export_string(src, state, q) {
        Ok(item) => Step::Done(Ok(Value::Node(item))),
        Err(ParseError::Miss) => Step::Call(Rule::Node(NodeRule::Expression), q, Frame::Forward),
        Err(e) => failed(e),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn attached_attributes_start_at_keyword_and_preserve_inner_comma_and_line_break() {
        for mode in [Mode::Ts, Mode::Tsx] {
            check_attributes(mode, "with", false);
            check_attributes(mode, "assert", true);
        }
    }

    fn check_attributes(mode: Mode, kw: &str, legacy: bool) {
        let src = alloc::format!("  {kw} {{\n type:'json', 'key':x, }}");
        let rule = Rule::Node(NodeRule::ModuleAttributes);
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut s, request(64), rule)
        else {
            panic!("attributes")
        };
        assert_eq!((n.span.start, n.span.stop), (2, src.len()));
        let Kind::ImportAttributes(assertion, ref xs, true) = s.node(n.id).unwrap().kind else {
            panic!("fields")
        };
        assert_eq!(assertion, legacy);
        assert!(xs.trailing_comma);
        assert_eq!(xs.values.len(), 2);
        assert_eq!(xs.span.start, kw.len() + 4);
    }

    #[test]
    fn assert_fallback_spends_a_depth_even_on_miss_and_words_require_a_brace() {
        let mut s = Parser::empty(Mode::Ts);
        let rule = Rule::Node(NodeRule::ModuleAttributes);
        assert!(matches!(
            probe_incremental(b"x", &mut s, request(1), rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"x", &mut s, request(2), rule),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"with:{}", &mut s, request(64), rule),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
    }

    #[test]
    fn quoted_module_specifiers_commit_before_the_expression_fallback() {
        let mut s = Parser::empty(Mode::Tsx);
        let rule = Rule::Node(NodeRule::ModuleSpecifier);
        let Ok(Value::Node(n)) = probe_incremental(b"'m'+x", &mut s, request(1), rule) else {
            panic!("quoted")
        };
        assert_eq!(n.span.stop, 3);
        assert!(matches!(
            probe_incremental(b"a,b", &mut s, request(1), rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let Ok(Value::Node(n)) = probe_incremental(b"a,b", &mut s, request(64), rule) else {
            panic!("expression")
        };
        assert_eq!(n.span.stop, 3);
    }
}
