#[cfg(test)]
mod tests {
    use seedbed_typescript::Goal::{
        JsxAttribute, JsxChild, JsxTag, Normal, Regex, TaggedTemplateContinuation,
        TemplateContinuation, TemplateStart, TypeDelimiter,
    };
    use seedbed_typescript::LexError::{NonOctalDecimalEscape, UnterminatedRegex};
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::ParseError::{Lexical, Miss};
    use seedbed_typescript::{Goal, Mode, Terminal, TokenKind as Kind, Trace, scan, terminal};
    use std::mem::discriminant;

    const SOURCE: &[u8] = include_bytes!("../resources/scan/goals/file__1.tsx");

    fn check(log: &Trace, index: usize, (goal, kind, start, stop): (Goal, Kind, usize, usize)) {
        let token = log.token(index).unwrap();
        assert_eq!(discriminant(&token.goal), discriminant(&goal));
        assert!(token.kind == kind);
        assert_eq!((token.span.start, token.span.stop), (start, stop));
    }

    fn try_other_goal(log: &mut Trace, pos: usize, kind: Kind) {
        let goal = match pos {
            14 | 19 | 35 | 39 | 47 | 62 => Normal,
            42 => TemplateContinuation,
            52 => TypeDelimiter,
            57 => Regex,
            _ => return,
        };
        let saved = log.checkpoint();
        let want = Terminal { goal, kind };
        let err = terminal(SOURCE, log, pos, Tsx, want).err().unwrap();
        match pos {
            14 | 42 => assert!(matches!(
                err, Lexical(NonOctalDecimalEscape { offset }) if offset == pos + 1
            )),
            57 => assert!(matches!(err, Lexical(UnterminatedRegex { offset: 58 }))),
            _ => assert!(matches!(err, Miss)),
        }
        assert_eq!(log.checkpoint(), saved);
        assert!(log.token(saved).is_none());
    }

    const STEPS: [(Goal, Kind, usize, usize); 27] = [
        (JsxTag, Kind::Less, 0, 1),
        (JsxTag, Kind::Identifier, 1, 2),
        (TypeDelimiter, Kind::Less, 2, 3),
        (Normal, Kind::Identifier, 3, 4),
        (TypeDelimiter, Kind::Greater, 4, 5),
        (JsxTag, Kind::Identifier, 6, 13),
        (JsxTag, Kind::Equal, 13, 14),
        (JsxAttribute, Kind::StringLiteral, 14, 18),
        (JsxTag, Kind::Greater, 18, 19),
        (JsxChild, Kind::JsxText, 19, 23),
        (JsxChild, Kind::LeftBrace, 23, 24),
        (Normal, Kind::Identifier, 24, 27),
        (Normal, Kind::TemplateHead, 27, 31),
        (TemplateStart, Kind::TemplateHead, 31, 35),
        (Regex, Kind::Regex, 35, 39),
        (TemplateContinuation, Kind::TemplateTail, 39, 42),
        (TaggedTemplateContinuation, Kind::TemplateTail, 42, 46),
        (Normal, Kind::RightBrace, 46, 47),
        (JsxChild, Kind::JsxText, 47, 48),
        (JsxChild, Kind::LessSlash, 48, 50),
        (JsxTag, Kind::Identifier, 50, 51),
        (JsxTag, Kind::Greater, 51, 52),
        (Normal, Kind::RightShift, 53, 55),
        (Normal, Kind::Identifier, 56, 57),
        (Normal, Kind::Slash, 58, 59),
        (Normal, Kind::Identifier, 60, 61),
        (Normal, Kind::Semicolon, 61, 62),
    ];

    #[test]
    fn retry_across_jsx_types_templates_and_expressions() {
        let mut log = Trace::empty();
        let mut pos = 0;
        for (index, (goal, kind, start, stop)) in STEPS.into_iter().enumerate() {
            try_other_goal(&mut log, pos, kind);
            let want = Terminal { goal, kind };
            let span = terminal(SOURCE, &mut log, pos, Tsx, want).ok().unwrap();
            assert_eq!((span.start, span.stop), (start, stop));
            assert_eq!(log.checkpoint(), index + 1);
            pos = span.stop;
        }
        try_other_goal(&mut log, pos, Kind::Eof);
        let eof = scan(SOURCE, pos, Normal, Tsx).ok().unwrap();
        assert!(eof.preceding_line_break());
        log.push(eof).ok().unwrap();
        check(&log, STEPS.len(), (Normal, Kind::Eof, 63, 63));
        for (index, step) in STEPS.into_iter().enumerate() {
            check(&log, index, step);
        }
    }

    fn pair(mode: Mode, first: Goal, second: Goal) {
        let mut log = Trace::empty();
        let kind = Kind::LeftBrace;
        for (pos, goal) in [first, second].into_iter().enumerate() {
            let wrong = Kind::RightBrace;
            let result = terminal(b"{{", &mut log, pos, mode, Terminal { goal, kind: wrong });
            assert!(matches!(result, Err(Miss)));
            assert_eq!(log.checkpoint(), pos);
            assert!(log.token(pos).is_none());
            assert!(terminal(b"{{", &mut log, pos, mode, Terminal { goal, kind }).is_ok());
        }
        check(&log, 0, (first, kind, 0, 1));
        check(&log, 1, (second, kind, 1, 2));
    }

    #[test]
    fn terminal_accepts_every_pair_of_goals_at_shared_delimiters() {
        for (first, ..) in STEPS {
            for (second, ..) in STEPS {
                pair(Ts, first, second);
                pair(Tsx, first, second);
            }
        }
    }
}
