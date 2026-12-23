use super::list::{self, Head};
use super::{Frame, Reply, Step, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Flavor {
    Ordinary,
    Tagged,
    Type,
}

fn span_rule(flavor: Flavor) -> NodeRule {
    match flavor {
        Flavor::Ordinary => NodeRule::TemplateSpan,
        Flavor::Tagged => NodeRule::TaggedTemplateSpan,
        Flavor::Type => NodeRule::TemplateTypeSpan,
    }
}

fn next_span(flavor: Flavor, head: NodeId, spans: Head) -> Step {
    let child = Request {
        pos: spans.items.span.stop,
        depth: spans.depth,
        context: spans.context,
    };
    Step::Call(
        Rule::Node(span_rule(flavor)),
        child,
        Frame::TemplateSpans(flavor, head, spans),
    )
}

pub(super) fn start(src: &[u8], state: &mut Parser, inner: Request, flavor: Flavor) -> Step {
    let goal = match flavor {
        Flavor::Ordinary | Flavor::Type => Goal::TemplateStart,
        Flavor::Tagged => Goal::Normal,
    };
    let token = match scan(src, inner.pos, goal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if token.kind == TokenKind::NoSubstitutionTemplateLiteral && !matches!(flavor, Flavor::Type) {
        return match record(
            state,
            inner.context,
            token,
            Kind::NoSubstitutionTemplateLiteral,
        ) {
            Ok(node) => Step::Done(Ok(Value::Node(node))),
            Err(e) => failed(e),
        };
    }
    if token.kind != TokenKind::TemplateHead {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    match record(state, inner.context, token, Kind::TemplateHead) {
        Ok(head) => next_span(flavor, head.id, list::begin(saved, inner, head.span)),
        Err(e) => failed(e),
    }
}

pub(super) fn span(inner: Request, flavor: Flavor) -> Step {
    let target = match flavor {
        Flavor::Ordinary | Flavor::Tagged => NodeRule::Expression,
        Flavor::Type => NodeRule::Type,
    };
    let context = match flavor {
        Flavor::Ordinary | Flavor::Tagged => Context {
            allow_in: true,
            ..inner.context
        },
        Flavor::Type => inner.context,
    };
    Step::Call(
        Rule::Node(target),
        Request { context, ..inner },
        Frame::TemplateChild(flavor, inner.context),
    )
}

fn continuation(
    src: &[u8],
    state: &mut Parser,
    flavor: Flavor,
    context: Context,
    child: Parsed,
) -> Step {
    let goal = match flavor {
        Flavor::Ordinary | Flavor::Type => Goal::TemplateContinuation,
        Flavor::Tagged => Goal::TaggedTemplateContinuation,
    };
    let offset = child.span.stop;
    let token = match scan(src, offset, goal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let kind = if token.kind == TokenKind::TemplateMiddle {
        Kind::TemplateMiddle
    } else if token.kind == TokenKind::TemplateTail {
        Kind::TemplateTail
    } else {
        return failed(ParseError::SyntaxError { offset });
    };
    let literal = match record(state, context, token, kind) {
        Ok(node) => node,
        Err(e) => return failed(e),
    };
    let kind = match flavor {
        Flavor::Ordinary | Flavor::Tagged => Kind::TemplateSpan(child.id, literal.id),
        Flavor::Type => Kind::TemplateLiteralTypeSpan(child.id, literal.id),
    };
    publish(
        state,
        Node {
            span: Span {
                start: child.span.start,
                stop: literal.span.stop,
            },
            context,
            kind,
        },
    )
}

pub(super) fn after_child(
    src: &[u8],
    state: &mut Parser,
    flavor: Flavor,
    context: Context,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(child)) => continuation(src, state, flavor, context, child),
        other => Step::Done(other),
    }
}

fn is_tail(state: &Parser, id: NodeId) -> bool {
    let Some(span) = state.node(id) else {
        return false;
    };
    let (Kind::TemplateSpan(_, lit) | Kind::TemplateLiteralTypeSpan(_, lit)) = span.kind else {
        return false;
    };
    let Some(node) = state.node(lit) else {
        return false;
    };
    matches!(node.kind, Kind::TemplateTail)
}

fn finish(state: &mut Parser, flavor: Flavor, head: NodeId, spans: Head) -> Step {
    let span = Span {
        start: spans.start,
        stop: spans.items.span.stop,
    };
    let kind = match flavor {
        Flavor::Ordinary | Flavor::Tagged => Kind::TemplateExpression(head, spans.items),
        Flavor::Type => Kind::TemplateLiteralType(head, spans.items),
    };
    publish(
        state,
        Node {
            span,
            context: spans.context,
            kind,
        },
    )
}

pub(super) fn after_span(
    state: &mut Parser,
    flavor: Flavor,
    head: NodeId,
    spans: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => {
            let next = list::append(spans, item, item.span.stop, false);
            if is_tail(state, item.id) {
                finish(state, flavor, head, next)
            } else {
                next_span(flavor, head, next)
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: spans.items.span.stop,
        }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(spans.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Goal, Mode, NodeRule, ParseError, Rule};
    use core::mem::discriminant;

    const ORDINARY: Rule = Rule::Node(NodeRule::TemplateExpression);
    const TAGGED: Rule = Rule::Node(NodeRule::TaggedTemplate);
    const TYPE: Rule = Rule::Node(NodeRule::TemplateLiteralType);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                decorator: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn plain_literals_belong_only_to_expression_templates() {
        for (rule, goal) in [(ORDINARY, Goal::TemplateStart), (TAGGED, Goal::Normal)] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(Value::Node(p)) = probe_incremental(b" `lit`x", &mut state, request(1), rule)
            else {
                panic!("expected a plain literal")
            };
            assert_eq!((p.span.start, p.span.stop), (1, 6));
            assert!(matches!(
                state.node(p.id).unwrap().kind,
                Kind::NoSubstitutionTemplateLiteral
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let first = state.log.token(0).unwrap();
            assert_eq!(discriminant(&first.goal), discriminant(&goal));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"`lit`", &mut state, request(1), TYPE),
            Err(StageError::Parse(ParseError::Miss))
        ));
        for rule in [ORDINARY, TAGGED, TYPE] {
            assert!(matches!(
                probe_incremental(b"x", &mut state, request(1), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
    }
}
