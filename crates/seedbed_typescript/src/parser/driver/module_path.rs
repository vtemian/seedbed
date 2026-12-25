use super::cursor::{self, Read};
use super::{Frame, ModuleFrame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::entity::{qualify, read_finish_entity};
use crate::parser::full::{Parsed, Parser, Request};
use crate::parser::named::property_word;
use crate::parser::namespace_word::read_namespace_name;
use crate::parser::primary::read_private_name;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Token, TokenKind};

fn word(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Result<Parsed, ParseError> {
    match read_private_name(src, state, q) {
        Ok(private) => Err(ParseError::SyntaxError {
            offset: private.span.stop,
        }),
        Err(ParseError::Miss) => read_namespace_name(src, state, q, false),
        Err(e) => Err(e),
    }
}

fn right(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    item: &Token,
) -> Result<Parsed, ParseError> {
    let name = word(src, state, q)?;
    if item.preceding_line_break() {
        let next = match scan(src, name.span.stop, Goal::Normal, state.mode) {
            Ok(next) => next,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if !next.preceding_line_break() && property_word(next.kind) {
            return Err(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
    }
    Ok(name)
}

fn part(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Result<Parsed, ParseError> {
    let dot = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if dot.kind != TokenKind::Dot {
        return Err(ParseError::Miss);
    }
    let next = match scan(src, dot.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Less {
        return Err(ParseError::Miss);
    }
    let child = Request {
        pos: dot.span.stop,
        ..q
    };
    state.log.push(dot)?;
    right(src, state, child, &next)
}

fn rest(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    mut head: Parsed,
) -> Result<(Parsed, usize), ParseError> {
    loop {
        let child = Request {
            pos: head.span.stop,
            ..q
        };
        let right = match part(src, state, child) {
            Ok(name) => name,
            Err(ParseError::Miss) => return read_finish_entity(src, state, head),
            Err(e) => return Err(e),
        };
        head = qualify(state, q.context, head, right)?;
    }
}

fn path(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Result<(Parsed, usize), ParseError> {
    let head = read_namespace_name(src, state, q, false)?;
    rest(src, state, q, head)
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, q: Request, reply: Reply) -> Step {
    let Err(StageError::Parse(ParseError::Miss)) = reply else {
        return Step::Done(reply);
    };
    match path(src, state, q) {
        Ok((node, stop)) => cursor::done(Read { node, stop }),
        Err(e) => failed(e),
    }
}

pub(super) fn start(q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ExternalModuleReference),
        q,
        Frame::Modules(ModuleFrame::Reference(q)),
    )
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    #[test]
    fn path_reuses_depth_and_leaves_the_angle_after_a_dot() {
        let mut state = Parser::empty(Mode::Ts);
        let q = Request {
            pos: 0,
            depth: 2,
            context: Context::root(),
        };
        let rule = Rule::Node(NodeRule::ModuleReference);
        let Ok(Value::At(head, stop)) = probe_incremental(b"A.B.C.D.<T>", &mut state, q, rule)
        else {
            panic!("dotted type")
        };
        assert_eq!((head.span.stop, stop), (7, 8));
        assert!(matches!(
            state.node(head.id).unwrap().kind,
            Kind::QualifiedName { .. }
        ));
        assert_eq!(state.log.checkpoint(), 8);
        for (src, offset) in [("A.#private", 10), ("A.\nB C", 3), ("A.!", 2)] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, q, rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: got })) if got == offset
            ));
        }
        let Ok(Value::Node(name)) = probe_incremental(b"require.x", &mut state, q, rule) else {
            panic!("qualified require")
        };
        assert_eq!(name.span.stop, 9);
        let shallow = Request { depth: 1, ..q };
        assert!(matches!(
            probe_incremental(b"A", &mut state, shallow, rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
