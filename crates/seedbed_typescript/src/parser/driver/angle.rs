use super::list::{self, Head};
use super::yield_expression::{binary_lead, expression_start};
use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, type_ahead};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Site {
    Type,
    Expression,
}

pub(super) fn argument(src: Input<'_, '_>, mode: Mode, inner: Request) -> Step {
    let first = match scan(src, inner.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if first.kind == TokenKind::Comma {
        return failed(ParseError::SyntaxError {
            offset: first.span.start,
        });
    }
    if type_ahead::ahead(src, mode, inner.context, &first) {
        Step::Call(Rule::Node(NodeRule::Type), inner, Frame::Forward)
    } else {
        failed(ParseError::Miss)
    }
}

fn rejected(state: &mut Parser, site: Site, saved: usize, issue: ParseError) -> Step {
    if matches!(site, Site::Expression)
        && matches!(
            issue,
            ParseError::Miss | ParseError::Lexical(_) | ParseError::SyntaxError { .. }
        )
    {
        state.log.rewind(saved);
        return failed(ParseError::Miss);
    }
    failed(issue)
}

fn request(site: Site, head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(NodeRule::TypeArgument),
        child,
        Frame::Types(Box::new(TypeFrame::Angle(site, head))),
    )
}

fn hole(state: &mut Parser, head: Head, comma: Token) -> Result<Head, ParseError> {
    let pos = head.items.span.stop;
    let item = state.push(Node {
        span: Span {
            start: pos,
            stop: pos,
        },
        context: head.context,
        kind: Kind::MissingTypeReference,
    })?;
    let stop = comma.span.stop;
    state.log.push(comma)?;
    Ok(list::append(head, item, stop, true))
}

fn next(src: Input<'_, '_>, state: &mut Parser, site: Site, mut head: Head) -> Step {
    loop {
        if !head.context.type_probe {
            return request(site, head);
        }
        let t = match scan(src, head.items.span.stop, Goal::Normal, state.mode) {
            Ok(item) => item,
            Err(e) => return rejected(state, site, head.saved, ParseError::Lexical(e)),
        };
        if t.kind != TokenKind::Comma {
            return request(site, head);
        }
        head = match hole(state, head, t) {
            Err(e) => return failed(e),
            Ok(after) => after,
        };
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request, site: Site) -> Step {
    if src.javascript.is_some() {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let left = match scan(src, inner.pos, Goal::TypeDelimiter, state.mode) {
        Ok(t) => t,
        Err(e) => return rejected(state, site, saved, ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::Less {
        return failed(ParseError::Miss);
    }
    let head = list::begin(saved, inner, left.span);
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    next(src, state, site, head)
}

fn excludes(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Less
            | TokenKind::Greater
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::GreaterEqual
            | TokenKind::RightShift
            | TokenKind::RightShiftAssign
            | TokenKind::UnsignedRightShift
            | TokenKind::UnsignedRightShiftAssign
    )
}

fn direct(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::LeftParen | TokenKind::TemplateHead | TokenKind::NoSubstitutionTemplateLiteral
    )
}

fn allowed(src: Input<'_, '_>, mode: Mode, allow_in: bool, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if excludes(t.kind) {
        return false;
    }
    if direct(t.kind) {
        return true;
    }
    if t.preceding_line_break() {
        return true;
    }
    if binary_lead(allow_in, t.kind) {
        return true;
    }
    !expression_start(src, mode, allow_in, &t)
}

fn close_goal(site: Site) -> Goal {
    match site {
        Site::Type => Goal::TypeDelimiter,
        Site::Expression => Goal::Normal,
    }
}

fn commit(state: &mut Parser, head: Head, right: Token) -> Step {
    let span = Span {
        start: head.start,
        stop: right.span.stop,
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

fn finish(src: Input<'_, '_>, state: &mut Parser, site: Site, head: Head) -> Step {
    let pos = head.items.span.stop;
    let right = match scan(src, pos, close_goal(site), state.mode) {
        Ok(t) => t,
        Err(e) => return rejected(state, site, head.saved, ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::Greater {
        if matches!(site, Site::Type) && head.context.type_probe {
            let span = Span {
                start: head.start,
                stop: pos,
            };
            return Step::Done(Ok(Value::Delimited(span, head.items)));
        }
        let issue = ParseError::SyntaxError {
            offset: right.span.start,
        };
        return rejected(state, site, head.saved, issue);
    }
    if matches!(site, Site::Expression)
        && !allowed(src, state.mode, head.context.allow_in, right.span.stop)
    {
        return rejected(state, site, head.saved, ParseError::Miss);
    }
    commit(state, head, right)
}

pub(super) fn after_item(
    src: Input<'_, '_>,
    state: &mut Parser,
    site: Site,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            let saved = head.saved;
            let after = match list::comma_at(src, state, head, item.node, item.stop) {
                Ok(updated) => updated,
                Err(e) => return rejected(state, site, saved, e),
            };
            if after.items.trailing_comma {
                next(src, state, site, after)
            } else {
                finish(src, state, site, after)
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => finish(src, state, site, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(StageError::Parse(e)) => rejected(state, site, head.saved, e),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Goal, LexError, Mode, NodeRule, ParseError, Rule};

    const ITEM: Rule = Rule::Node(NodeRule::TypeArgument);
    const TYPES: Rule = Rule::Delimited(DelimitedRule::TypeArguments);
    const EXPR: Rule = Rule::Delimited(DelimitedRule::TypeArgumentsInExpression);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    fn check_argument_cursor(rule: Rule, src: &str) {
        let mut s = Parser::empty(Mode::Ts);
        let bytes = src.as_bytes();
        let Step::Call(Rule::Node(NodeRule::TypeArgument), q, frame) =
            enter(bytes, &mut s, request(64, false), rule)
        else {
            panic!("expected an argument")
        };
        let child = probe_incremental(bytes, &mut s, q, Rule::Node(NodeRule::ElementAccess));
        assert!(matches!(child, Ok(Value::At(p, 4)) if p.span.stop == 3));
        let next = resume(bytes, &mut s, frame, child);
        if src.contains(',') {
            assert!(
                matches!(next, Step::Call(Rule::Node(NodeRule::TypeArgument), q, _) if q.pos == 6)
            );
            assert_eq!(s.log.token(4).unwrap().span.start, 5);
        } else {
            let Step::Done(Ok(Value::Delimited(span, args))) = next else {
                panic!("expected a closed argument list")
            };
            assert_eq!(span.stop, bytes.len());
            assert_eq!(args.span.stop, 4);
            assert_eq!(s.node(args.values[0]).unwrap().span.stop, 3);
        }
    }

    #[test]
    fn a_type_argument_uses_the_cursor_for_its_comma_or_closing_angle() {
        for rule in [TYPES, EXPR] {
            check_argument_cursor(rule, "<[x] >");
            check_argument_cursor(rule, "<[x] ,>");
        }
    }

    #[test]
    fn leads_spend_child_depth_only_after_the_guard() {
        for src in ["", ">", "=", "-", "(-x)", ";", "#x", "((/*"] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, false), ITEM),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        for src in ["number", "-1", "((-1))", "(@x)", "()", "(('"] {
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, true), ITEM),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"  ,", &mut s, request(1, true), ITEM),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
    }

    #[test]
    fn list_after_a_recovered_type_uses_its_consumed_cursor() {
        let src = b"<! .x, string>";
        for rule in [TYPES, EXPR] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Delimited(span, args)) =
                probe_incremental(src, &mut s, request(64, true), rule)
            else {
                panic!("expected a completed argument list")
            };
            assert_eq!(span.stop, src.len());
            assert_eq!(args.values.len(), 2);
            assert_eq!(s.node(args.values[0]).unwrap().span.stop, 2);
            assert_eq!(args.span.stop, span.stop - 1);
            assert!(!args.trailing_comma);
        }
    }

    fn check_lists(rule: Rule) {
        for src in ["", "=", ">", "x", " /*x*/ (", ";", "<=", "<<="] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, false), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        for (src, count, end, trailing) in [
            (" <> ", 0, 2, false),
            (" <number >", 1, 8, false),
            (" <number, string, >", 2, 17, true),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Delimited(span, items)) =
                probe_incremental(src.as_bytes(), &mut s, request(64, false), rule)
            else {
                panic!("expected arguments in {src}")
            };
            assert_eq!((span.start, span.stop), (1, src.find('>').unwrap() + 1));
            assert_eq!((items.span.start, items.span.stop), (2, end));
            assert_eq!(
                (items.values.len(), items.trailing_comma),
                (count, trailing)
            );
        }
        for src in ["<", "<,>", "<number>", "<>", "<<T", "< , , T>"] {
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, true), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
    }

    #[test]
    fn lists_distinguish_absence_and_empty_or_trailing_items() {
        check_lists(TYPES);
        check_lists(EXPR);
    }

    #[test]
    fn probe_holes_are_zero_width_and_only_an_ordinary_list_recovers_its_close() {
        for rule in [TYPES, EXPR] {
            let mut s = Parser::empty(Mode::Tsx);
            let src = b"< , ,number,>";
            let Ok(Value::Delimited(_, items)) =
                probe_incremental(src, &mut s, request(64, true), rule)
            else {
                panic!("expected a probe list")
            };
            assert!(items.trailing_comma);
            assert_eq!(items.values.len(), 3);
            for (i, start) in [1, 3].into_iter().enumerate() {
                let hole = s.node(items.values[i]).unwrap();
                assert!(matches!(hole.kind, Kind::MissingTypeReference));
                assert_eq!((hole.span.start, hole.span.stop), (start, start));
            }
            assert_eq!(s.log.checkpoint(), 6);
        }
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Delimited(span, _)) =
            probe_incremental(b"<number ;", &mut s, request(64, true), TYPES)
        else {
            panic!("expected missing closing angle")
        };
        assert_eq!((span.stop, s.log.checkpoint()), (7, 2));
        assert!(matches!(
            probe_incremental(b"<number ;", &mut s, request(64, true), EXPR),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 2);
    }

    #[test]
    fn syntax_and_scanner_errors_are_speculative_only_in_expressions() {
        for (src, offset) in [("< ,>", 2), ("<number, ,>", 9), ("<number  ;", 9)] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, false), TYPES),
                Err(StageError::Parse(ParseError::SyntaxError { offset: p })) if p == offset
            ));
            let saved = s.log.checkpoint();
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, false), EXPR),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), saved);
        }
        for (src, depth) in [("/*", 1), ("< /*", 1), ("< , , /*", 1), ("<number /*", 64)] {
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(depth, true), TYPES),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                ))) if offset == src.len()
            ));
            let saved = s.log.checkpoint();
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(depth, true), EXPR),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), saved);
        }
    }

    #[test]
    fn the_close_splits_only_in_type_positions_and_follow_is_unconsumed() {
        for suffix in ["(", "`ok`", "`x${a}`", "\nname", " * x", " ;", ""] {
            let src = alloc::format!("<number>{suffix}");
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Delimited(span, _)) =
                probe_incremental(src.as_bytes(), &mut s, request(64, false), EXPR)
            else {
                panic!("expected an expression type list for {src}")
            };
            assert_eq!((span.stop, s.log.checkpoint()), (8, 3));
            assert!(matches!(s.log.token(2).unwrap().goal, Goal::Normal));
        }
        for suffix in [
            "+", "-", ">", ">=", "=", " <", "\n+", " >>=", " name", " /*",
        ] {
            let src = alloc::format!("<number>{suffix}");
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, false), EXPR),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, false), TYPES),
                Ok(Value::Delimited(span, _)) if span.stop == 8
            ));
            assert!(matches!(s.log.token(2).unwrap().goal, Goal::TypeDelimiter));
        }
    }

    #[test]
    fn speculative_comma_holes_preserve_the_first_explicit_argument_trivia() {
        let mut long = b"<".to_vec();
        long.resize(513, b',');
        long.push(b'>');
        for rule in [EXPR, TYPES] {
            check_holes(rule, &long);
        }
    }

    fn check_holes(rule: Rule, long: &[u8]) {
        for (src, probe, pos, count) in [
            ("< /*π*/ , ,  T>".as_bytes(), true, 12, 3),
            ("< /*π*/ , ,  T>".as_bytes(), false, 1, 1),
            (b"< /*".as_slice(), false, 1, 1),
            (long, true, 513, 513),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let Step::Call(Rule::Node(NodeRule::TypeArgument), child, _) =
                enter(src, &mut state, request(2, probe), rule)
            else {
                panic!("expected the first explicit argument")
            };
            assert_eq!((child.pos, child.depth), (pos, 1));
            assert_eq!(child.context.type_probe, probe);
            assert_eq!(state.log.checkpoint(), count);
        }
    }
}
