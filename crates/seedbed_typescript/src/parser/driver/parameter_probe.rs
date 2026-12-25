use super::groups::{self, Head as Groups};
use super::list::{self, Head};
use super::{Frame, ParameterFrame, Reply, Step, comma, cursor, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Parser, Request};
use crate::parser::named_list::read_named_comma;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Action {
    Parameter,
    Annotation(usize),
    Initializer(usize),
}

fn child(head: &Head, pos: usize) -> Request {
    Request {
        pos,
        depth: head.depth,
        context: head.context,
    }
}

fn next(head: Head) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Parameter),
        child(&head, head.items.span.stop),
        Frame::Parameters(Box::new(ParameterFrame::ParameterProbe(
            Action::Parameter,
            head,
        ))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    if !q.context.type_probe {
        return comma::parameters(src, state, q);
    }
    let left = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    let head = list::begin(state.log.checkpoint(), q, left.span);
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    next(head)
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let pos = head.items.span.stop;
    let t = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind == TokenKind::RightParen {
        return comma::close(src, state, head);
    }
    let span = Span {
        start: head.start,
        stop: pos,
    };
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

fn skip(mut head: Head, pos: usize, trailing: bool) -> Step {
    head.items.span.stop = pos;
    head.items.trailing_comma = trailing;
    next(head)
}

fn separator(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    match read_named_comma(src, state, pos) {
        Ok(stop) => skip(head, stop, true),
        Err(ParseError::Miss) => skip(head, pos, false),
        Err(e) => failed(e),
    }
}

fn initializer(head: Head, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        child(&head, pos),
        Frame::Parameters(Box::new(ParameterFrame::ParameterProbe(
            Action::Initializer(pos),
            head,
        ))),
    )
}

fn annotation(head: Head, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Annotation),
        child(&head, pos),
        Frame::Parameters(Box::new(ParameterFrame::ParameterProbe(
            Action::Annotation(pos),
            head,
        ))),
    )
}

fn question(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind != TokenKind::Question {
        return annotation(head, pos);
    }
    let stop = t.span.stop;
    if let Err(e) = state.log.push(t) {
        return failed(e);
    }
    annotation(head, stop)
}

fn reserved(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwConst | TokenKind::KwDefault | TokenKind::KwExport | TokenKind::KwIn
    )
}

fn stalled(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwVoid
            | TokenKind::KwNull
            | TokenKind::KwTypeof
            | TokenKind::KwNew
            | TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::KwImport
            | TokenKind::Bar
            | TokenKind::Ampersand
            | TokenKind::StringLiteral
            | TokenKind::NumericLiteral
            | TokenKind::BigIntLiteral
            | TokenKind::Star
            | TokenKind::Bang
            | TokenKind::NoSubstitutionTemplateLiteral
            | TokenKind::TemplateHead
            | TokenKind::Less
    )
}

pub(super) fn after_groups(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    mods: Option<Items>,
) -> Step {
    if let Some(items) = mods {
        return question(src, state, head, items.span.stop);
    }
    let t = match scan(src, head.items.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let stop = t.span.stop;
    if reserved(t.kind) {
        if let Err(e) = state.log.push(t) {
            return failed(e);
        }
        return question(src, state, head, stop);
    }
    if !stalled(t.kind) {
        return close(src, state, head);
    }
    if let Err(e) = state.log.push(t) {
        return failed(e);
    }
    skip(head, stop, false)
}

fn missing(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let inner = child(&head, head.items.span.stop);
    let t = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind != TokenKind::Question {
        return groups::begin(Groups {
            saved: head.saved,
            inner,
            target: groups::Target::Probe(head),
        });
    }
    let stop = t.span.stop;
    if let Err(e) = state.log.push(t) {
        return failed(e);
    }
    annotation(head, stop)
}

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    action: Action,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => match action {
                Action::Parameter => match list::comma(src, state, head, item.node) {
                    Ok(after) => next(after),
                    Err(e) => failed(e),
                },
                Action::Annotation(_) => initializer(head, item.stop),
                Action::Initializer(_) => separator(src, state, head, item.stop),
            },
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => match action {
            Action::Parameter => missing(src, state, head),
            Action::Annotation(pos) => initializer(head, pos),
            Action::Initializer(pos) => separator(src, state, head, pos),
        },
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Mode, NodeRule, Rule};

    const PARAMETERS: Rule = Rule::Delimited(DelimitedRule::ParameterList);

    fn request(pos: usize) -> Request {
        Request {
            pos,
            depth: 64,
            context: Context {
                type_probe: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn discarded_entries_consume_tokens_without_adding_parameter_nodes() {
        for (src, count, trailing) in [
            ("(x y)", 2, false),
            ("(?=,x,)", 1, true),
            ("(@a ?,)", 0, true),
            ("(x, void null 1)", 1, false),
            ("(?,#p)", 1, false),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Delimited(span, list)) =
                probe_incremental(src.as_bytes(), &mut s, request(0), PARAMETERS)
            else {
                panic!("failed to probe {src}")
            };
            assert_eq!(span.stop, src.len(), "{src}");
            assert_eq!(list.values.len(), count, "{src}");
            assert_eq!(list.trailing_comma, trailing, "{src}");
        }
    }

    #[test]
    fn a_missing_close_keeps_the_stop_before_trivia_and_adds_no_token() {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Delimited(span, list)) =
            probe_incremental(b" (x,   ]", &mut s, request(0), PARAMETERS)
        else {
            panic!("expected an incomplete list")
        };
        assert_eq!((span.start, span.stop, list.span.stop), (1, 4, 4));
        assert!(list.trailing_comma);
        assert_eq!(s.log.checkpoint(), 3);
    }

    #[test]
    fn a_pending_nameless_type_rolls_back_the_whole_list() {
        let mut s = Parser::empty(Mode::Ts);
        let src = b"p(x,@a ?: {[K in T]: U; get x(){class C{}}})";
        let id = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(src, &mut s, request(0), id).is_ok());
        assert!(matches!(
            suspend_declaration(src, &mut s, request(1), PARAMETERS),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }
}
