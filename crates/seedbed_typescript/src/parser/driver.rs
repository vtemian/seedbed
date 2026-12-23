mod yield_expression;

use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value, parse_rule};
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

type Reply = Result<Value, StageError>;

#[derive(Clone, Copy)]
enum Frame {
    Forward,
    AfterYield(Request),
    Initializer(usize),
    YieldOperand(yield_expression::Head),
}

struct Stack {
    slots: Vec<Frame>,
    live: usize,
}

impl Stack {
    fn push(&mut self, frame: Frame) {
        if self.live < self.slots.len() {
            self.slots[self.live] = frame;
        } else {
            self.slots.push(frame);
        }
        self.live += 1;
    }

    fn pop(&mut self) -> Option<Frame> {
        if self.live == 0 {
            return None;
        }
        self.live -= 1;
        Some(self.slots[self.live])
    }
}

enum Step {
    Call(Rule, Request, Frame),
    Done(Reply),
}

fn failed(error: ParseError) -> Step {
    Step::Done(Err(StageError::Parse(error)))
}

fn initializer_target(src: &[u8], state: &mut Parser, child: Request, saved: usize) -> Step {
    if child.context.type_probe {
        let next = match scan(src, child.pos, Goal::Normal, state.mode) {
            Ok(item) => item,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if matches!(
            next.kind,
            TokenKind::Comma
                | TokenKind::RightParen
                | TokenKind::RightBracket
                | TokenKind::RightBrace
        ) {
            let item = Node {
                kind: Kind::Identifier,
                context: child.context,
                span: Span {
                    start: child.pos,
                    stop: child.pos,
                },
            };
            return match state.push(item) {
                Ok(name) => Step::Done(Ok(Value::Node(name))),
                Err(e) => failed(e),
            };
        }
    }
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        child,
        Frame::Initializer(saved),
    )
}

fn initializer(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let equal = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if equal.kind != TokenKind::Equal {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let child = Request {
        pos: equal.span.stop,
        ..inner
    };
    if let Err(e) = state.log.push(equal) {
        return failed(e);
    }
    initializer_target(src, state, child, saved)
}

fn enter(src: &[u8], state: &mut Parser, request: Request, rule: Rule) -> Step {
    if request.depth == 0 {
        return failed(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match rule {
        Rule::Node(NodeRule::YieldExpression) => yield_expression::start(src, state, inner),
        Rule::Node(NodeRule::Initializer) => initializer(src, state, inner),
        Rule::Node(NodeRule::AssignmentExpression) => Step::Call(
            Rule::Node(NodeRule::YieldExpression),
            inner,
            Frame::AfterYield(inner),
        ),
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => Step::Done(parse_rule(src, state, request, rule)),
    }
}

fn resume(state: &mut Parser, frame: Frame, reply: Reply) -> Step {
    match frame {
        Frame::Forward => Step::Done(reply),
        Frame::YieldOperand(head) => yield_expression::finish(state, head, reply),
        Frame::AfterYield(child) => match reply {
            Err(StageError::Parse(ParseError::Miss)) => {
                Step::Call(Rule::Node(NodeRule::ArrowFunction), child, Frame::Forward)
            }
            other => Step::Done(other),
        },
        Frame::Initializer(saved) => {
            if matches!(reply, Err(StageError::Pending(_))) {
                state.log.rewind(saved);
            }
            Step::Done(reply)
        }
    }
}

pub fn probe_incremental(src: &[u8], state: &mut Parser, request: Request, rule: Rule) -> Reply {
    let mut stack = Stack {
        slots: Vec::new(),
        live: 0,
    };
    let mut step = enter(src, state, request, rule);
    loop {
        match step {
            Step::Call(target, child, frame) => {
                stack.push(frame);
                step = enter(src, state, child, target);
            }
            Step::Done(reply) => {
                let Some(frame) = stack.pop() else {
                    return reply;
                };
                step = resume(state, frame, reply);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Frame, Stack, probe_incremental};
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};
    use alloc::vec::Vec;

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn pending_through_the_initializer_cut_restores_a_nonempty_prefix() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"x = y";
        let leaf = Rule::Node(NodeRule::BindingIdentifier);
        assert!(matches!(
            probe_incremental(src, &mut state, request(1), leaf),
            Ok(Value::Node(_))
        ));
        let init = Rule::Node(NodeRule::Initializer);
        let q = Request {
            pos: 1,
            ..request(3)
        };
        assert!(matches!(
            probe_incremental(src, &mut state, q, init),
            Err(StageError::Pending(Rule::Node(NodeRule::ArrowFunction)))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            state.log.token(0).unwrap().kind,
            TokenKind::Identifier
        ));
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn depth_zero_takes_priority_at_each_entry() {
        let init = Rule::Node(NodeRule::Initializer);
        for depth in 0..3 {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(b"= /*", &mut state, request(depth), init),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(0), init),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"x", &mut state, request(1), init),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn type_probe_peeks_before_spending_child_depth() {
        let mut state = Parser::empty(Mode::Tsx);
        let init = Rule::Node(NodeRule::Initializer);
        let mut q = request(1);
        q.context.type_probe = true;
        let Ok(Value::Node(name)) = probe_incremental(b" =  ]", &mut state, q, init) else {
            panic!("expected a missing identifier in the type probe")
        };
        assert_eq!((name.span.start, name.span.stop), (2, 2));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            probe_incremental(b"= /*", &mut state, q, init),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { .. }
            )))
        ));
    }

    #[test]
    fn popping_and_retrying_reuses_the_top_slot() {
        let mut stack = Stack {
            slots: Vec::new(),
            live: 0,
        };
        stack.push(Frame::Initializer(5));
        stack.push(Frame::AfterYield(request(2)));
        assert!(matches!(stack.pop(), Some(Frame::AfterYield(_))));
        stack.push(Frame::Forward);
        assert_eq!(stack.slots.len(), 2);
        assert!(matches!(stack.pop(), Some(Frame::Forward)));
        assert!(matches!(stack.pop(), Some(Frame::Initializer(5))));
        assert!(stack.pop().is_none());
    }
}
