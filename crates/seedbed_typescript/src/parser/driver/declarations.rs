use super::comma::{self, Owner};
use super::import_token::{self, Mode};
use super::{Frame, Next, Step, failed, list, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, DeclarationKind, Kind, Node, Parser, Request};
use crate::parser::primary::permits_reference;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

fn missing(src: Input<'_, '_>, state: &Parser, context: Context, pos: usize) -> bool {
    let Ok(word) = scan(src, pos, Goal::Normal, state.mode) else {
        return false;
    };
    if word.kind != TokenKind::KwOf {
        return false;
    }
    let Ok(id) = scan(src, word.span.stop, Goal::Normal, state.mode) else {
        return false;
    };
    if !(NameRole::Ordinary.accepts(id.kind) && permits_reference(context, id.kind)) {
        return false;
    }
    let Ok(end) = scan(src, id.span.stop, Goal::Normal, state.mode) else {
        return false;
    };
    end.kind == TokenKind::RightParen
}

pub(super) fn finish(
    state: &mut Parser,
    head: list::Head,
    kind: DeclarationKind,
    absent: bool,
) -> Step {
    let node = Node {
        span: Span {
            start: head.start,
            stop: head.items.span.stop,
        },
        context: head.context,
        kind: Kind::VariableDeclarationList(kind, head.items, absent),
    };
    publish(state, node)
}

fn contents(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    prefix: (usize, Span),
    kind: DeclarationKind,
) -> Step {
    let head = list::begin(prefix.0, q, prefix.1);
    if missing(src, state, q.context, prefix.1.stop) {
        finish(state, head, kind, true)
    } else {
        comma::next(src, state.mode, Owner::Declarations(kind), head)
    }
}

fn word(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    kind: DeclarationKind,
    key: TokenKind,
) -> Step {
    let saved = state.log.checkpoint();
    match import_token::take(src, state, q.pos, key, Mode::Word(q.context)) {
        Ok(span) => contents(src, state, q, (saved, span), kind),
        Err(e) => failed(e),
    }
}

pub(super) fn using_declaration(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    word(src, state, q, DeclarationKind::Using, TokenKind::KwUsing)
}

pub(super) fn await_using(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let mode = Mode::Word(q.context);
    let first = match import_token::take(src, state, q.pos, TokenKind::KwAwait, mode) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let second = match import_token::take(src, state, first.stop, TokenKind::KwUsing, mode) {
        Ok(span) => span,
        Err(ParseError::Miss) => {
            state.log.rewind(saved);
            return failed(ParseError::Miss);
        }
        Err(e) => return failed(e),
    };
    let span = Span {
        start: first.start,
        stop: second.stop,
    };
    contents(src, state, q, (saved, span), DeclarationKind::AwaitUsing)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::KwVar {
        word(src, state, q, DeclarationKind::Var, TokenKind::KwVar)
    } else if item.kind == TokenKind::KwLet {
        word(src, state, q, DeclarationKind::Let, TokenKind::KwLet)
    } else if item.kind == TokenKind::KwConst {
        word(src, state, q, DeclarationKind::Const, TokenKind::KwConst)
    } else {
        Step::Call(
            Rule::Node(NodeRule::UsingDeclaration),
            q,
            Frame::Retry(q, Next::AwaitUsing),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, DeclarationKind, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const RULE: Rule = Rule::Node(NodeRule::DeclarationList);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn list_span_keeps_both_keywords_and_the_trailing_comma() {
        let src = b"  await\nusing x = y, [a], ;";
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut s, request(), RULE) else {
                panic!("expected an await using list")
            };
            let Kind::VariableDeclarationList(DeclarationKind::AwaitUsing, items, false) =
                &s.node(p.id).unwrap().kind
            else {
                panic!("expected a nonmissing declaration list")
            };
            assert_eq!((p.span.start, p.span.stop), (2, 25));
            assert_eq!((items.span.start, items.span.stop), (13, 25));
            assert_eq!(items.values.len(), 2);
            assert!(items.trailing_comma);
            assert_eq!(s.log.checkpoint(), 10);
        }
    }

    #[test]
    fn empty_list_is_distinct_from_the_missing_for_of_binding() {
        for (src, missing) in [("let;", false), ("let of xs)", true)] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(p)) = probe_incremental(src.as_bytes(), &mut s, request(), RULE)
            else {
                panic!("expected a declaration list")
            };
            let Kind::VariableDeclarationList(DeclarationKind::Let, items, absent) =
                &s.node(p.id).unwrap().kind
            else {
                panic!("expected let")
            };
            assert!(items.values.is_empty());
            assert_eq!((items.span.start, items.span.stop), (3, 3));
            assert_eq!(*absent, missing);
            assert_eq!(s.log.checkpoint(), 1);
        }
    }

    #[test]
    fn reference_lookahead_observes_await_and_does_not_consume_the_probe() {
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request();
        q.context.await_context = true;
        let Ok(Value::Node(p)) = probe_incremental(b"var of await)", &mut s, q, RULE) else {
            panic!("expected a declaration for of")
        };
        let Kind::VariableDeclarationList(DeclarationKind::Var, items, false) =
            &s.node(p.id).unwrap().kind
        else {
            panic!("await is unavailable as a reference here")
        };
        assert_eq!(items.values.len(), 1);
        assert_eq!(items.span.stop, 6);
        assert_eq!(s.log.checkpoint(), 2);
    }

    #[test]
    fn await_without_using_rewinds_and_keyword_escapes_fail() {
        let mut s = Parser::empty(Mode::Ts);
        let rule = Rule::Node(NodeRule::AwaitUsingDeclaration);
        assert!(matches!(
            probe_incremental(b"await x", &mut s, request(), rule),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(br"await us\u0069ng x", &mut s, request(), rule),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
        ));
    }
}
