use alloc::vec::Vec;

use super::{Kind, Token};

pub enum Row {
    Html(usize, usize),
    Empty(usize, usize),
    Header(usize, usize),
    Number(usize),
    Times(usize, usize),
    Add(usize),
    Echo(usize, usize),
}

enum Mode {
    Top,
    Operand(Option<usize>, Option<usize>),
    Value(Option<usize>),
}

enum Emit {
    Zero,
    One(Row),
    Two(Row, Row),
}

pub enum Expected {
    Statement,
    Integer,
    OperatorOrEnd,
}

fn single(start: usize, stop: usize) -> bool {
    stop > start && stop - start == 1
}

fn after_value(plus: Option<usize>, start: usize, token: &Token) -> Result<(Mode, Emit), Expected> {
    match token.kind {
        Kind::Semicolon => {
            let end = Row::Echo(start, token.stop);
            let emit = match plus {
                Some(op) => Emit::Two(Row::Add(op), end),
                None => Emit::One(end),
            };
            Ok((Mode::Top, emit))
        }
        Kind::Plus if single(start, token.stop) => {
            let emit = match plus {
                Some(op) => Emit::One(Row::Add(op)),
                None => Emit::Zero,
            };
            Ok((Mode::Operand(Some(start), None), emit))
        }
        Kind::Star if single(start, token.stop) => {
            Ok((Mode::Operand(plus, Some(start)), Emit::Zero))
        }
        Kind::Html
        | Kind::OpenTag
        | Kind::EchoTag
        | Kind::CloseTag
        | Kind::Whitespace
        | Kind::Echo
        | Kind::Integer
        | Kind::Plus
        | Kind::Star
        | Kind::Eof => Err(Expected::OperatorOrEnd),
    }
}

fn transition(mode: &Mode, start: usize, token: &Token) -> Result<(Mode, Emit), Expected> {
    match *mode {
        Mode::Top => match token.kind {
            Kind::Html => Ok((Mode::Top, Emit::One(Row::Html(start, token.stop)))),
            Kind::Semicolon => Ok((Mode::Top, Emit::One(Row::Empty(start, token.stop)))),
            Kind::Echo => Ok((
                Mode::Operand(None, None),
                Emit::One(Row::Header(start, token.stop)),
            )),
            Kind::OpenTag
            | Kind::EchoTag
            | Kind::CloseTag
            | Kind::Whitespace
            | Kind::Integer
            | Kind::Plus
            | Kind::Star
            | Kind::Eof => Err(Expected::Statement),
        },
        Mode::Operand(plus, star) => {
            if matches!(token.kind, Kind::Integer) && single(start, token.stop) {
                let row = match star {
                    Some(op) => Row::Times(op, start),
                    None => Row::Number(start),
                };
                Ok((Mode::Value(plus), Emit::One(row)))
            } else {
                Err(Expected::Integer)
            }
        }
        Mode::Value(plus) => after_value(plus, start, token),
    }
}

pub struct Unexpected {
    pub expected: Expected,
    pub start: usize,
    pub token: Token,
}

fn terminal(raw: &Token) -> Option<Token> {
    let kind = match raw.kind {
        Kind::OpenTag | Kind::Whitespace => return None,
        Kind::EchoTag | Kind::Echo => Kind::Echo,
        Kind::CloseTag | Kind::Semicolon => Kind::Semicolon,
        Kind::Html => Kind::Html,
        Kind::Integer => Kind::Integer,
        Kind::Plus => Kind::Plus,
        Kind::Star => Kind::Star,
        Kind::Eof => Kind::Eof,
    };
    Some(Token {
        kind,
        stop: raw.stop,
    })
}

fn append(rows: &mut Vec<Row>, emit: Emit) {
    match emit {
        Emit::Zero => {}
        Emit::One(row) => rows.push(row),
        Emit::Two(a, b) => {
            rows.push(a);
            rows.push(b);
        }
    }
}

fn finish(rows: Vec<Row>, mode: &Mode, pos: usize) -> Result<Vec<Row>, Unexpected> {
    let expected = match mode {
        Mode::Top => return Ok(rows),
        Mode::Operand(_, _) => Expected::Integer,
        Mode::Value(_) => Expected::OperatorOrEnd,
    };
    Err(Unexpected {
        expected,
        start: pos,
        token: Token {
            kind: Kind::Eof,
            stop: pos,
        },
    })
}

pub fn parse_tokens(tokens: &[Token]) -> Result<Vec<Row>, Unexpected> {
    let mut rows = Vec::new();
    let mut mode = Mode::Top;
    let mut start = 0;
    let mut i = 0;
    while i < tokens.len() {
        let raw = &tokens[i];
        if let Some(token) = terminal(raw) {
            match transition(&mode, start, &token) {
                Ok((next, emit)) => {
                    mode = next;
                    append(&mut rows, emit);
                }
                Err(expected) => {
                    return Err(Unexpected {
                        expected,
                        start,
                        token,
                    });
                }
            }
        }
        start = raw.stop;
        i += 1;
    }
    finish(rows, &mode, start)
}

pub enum Error {
    Unsupported,
    Unexpected(Unexpected),
}

pub fn parse(source: &[u8]) -> Result<Vec<Row>, Error> {
    let Some(tokens) = super::scan(source) else {
        return Err(Error::Unsupported);
    };
    match parse_tokens(&tokens) {
        Ok(rows) => Ok(rows),
        Err(e) => Err(Error::Unexpected(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Emit, Error, Expected, Kind, Mode, Row, Token, Unexpected, parse, parse_tokens, transition,
    };
    use crate::initial::scan;
    use alloc::vec::Vec;

    #[test]
    fn file_errors() {
        assert!(matches!(parse(b"<?=10?>"), Err(Error::Unsupported)));
        assert!(matches!(parse(b"<?=* 10?>"), Err(Error::Unsupported)));
        assert!(matches!(
            parse(b"<?=1+*2?>"),
            Err(Error::Unexpected(Unexpected {
                expected: Expected::Integer,
                start: 5,
                token: Token {
                    kind: Kind::Star,
                    stop: 6
                },
            }))
        ));
        assert!(matches!(
            parse(b"<?=+1?>"),
            Err(Error::Unexpected(Unexpected {
                expected: Expected::Integer,
                start: 3,
                token: Token {
                    kind: Kind::Plus,
                    stop: 4
                },
            }))
        ));
        assert!(matches!(
            parse(b"<?=1 \r\n"),
            Err(Error::Unexpected(Unexpected {
                expected: Expected::OperatorOrEnd,
                start: 7,
                token: Token {
                    kind: Kind::Eof,
                    stop: 7
                },
            }))
        ));
    }

    #[test]
    fn long_flat_tree() {
        let mut source = Vec::from(b"<?=1".as_slice());
        for _ in 0..100_000 {
            source.extend_from_slice(b"+2*3");
        }
        source.extend_from_slice(b"?>");
        let rows = parse(&source).ok().unwrap();
        assert_eq!(rows.len(), 300_003);
        assert!(matches!(rows.last(), Some(Row::Echo(400_004, 400_006))));
    }

    #[test]
    fn projected_terminals() {
        let rows = parse(b"A<?php echo 1 + 2 * 3; ?>B").ok().unwrap();
        assert!(matches!(
            rows.as_slice(),
            [
                Row::Html(0, 1),
                Row::Header(7, 11),
                Row::Number(12),
                Row::Number(16),
                Row::Times(18, 20),
                Row::Add(14),
                Row::Echo(21, 22),
                Row::Empty(23, 25),
                Row::Html(25, 26)
            ]
        ));
        let rows = parse(b"A<?=1+2*3?>\r\nB").ok().unwrap();
        assert!(matches!(
            rows.as_slice(),
            [
                Row::Html(0, 1),
                Row::Header(1, 4),
                Row::Number(4),
                Row::Number(6),
                Row::Times(7, 8),
                Row::Add(5),
                Row::Echo(9, 13),
                Row::Html(13, 14)
            ]
        ));
    }

    #[test]
    fn projected_errors() {
        for (src, start, stop) in [(b"<?=?>".as_slice(), 3, 5), (b"<?=1 + ?>\r\n", 7, 11)] {
            let tokens = scan(src).unwrap();
            let err = parse_tokens(&tokens).err().unwrap();
            assert!(matches!(err.expected, Expected::Integer));
            assert!(matches!(err.token.kind, Kind::Semicolon));
            assert_eq!((err.start, err.token.stop), (start, stop));
        }
        let tokens = scan(b"<?=1 ").unwrap();
        assert!(matches!(
            parse_tokens(&tokens),
            Err(Unexpected {
                expected: Expected::OperatorOrEnd,
                start: 5,
                token: Token {
                    kind: Kind::Eof,
                    stop: 5
                }
            })
        ));
    }

    fn step(mode: &Mode, kind: Kind, start: usize, stop: usize) -> Result<(Mode, Emit), Expected> {
        transition(mode, start, &Token { kind, stop })
    }

    #[test]
    fn precedence_and_terminators() {
        let value = Mode::Value(Some(14));
        let (mode, emit) = step(&value, Kind::Star, 18, 19).ok().unwrap();
        assert!(matches!(emit, Emit::Zero));
        let (mode, emit) = step(&mode, Kind::Integer, 20, 21).ok().unwrap();
        assert!(matches!(emit, Emit::One(Row::Times(18, 20))));
        assert!(matches!(
            step(&mode, Kind::Semicolon, 21, 25),
            Ok((Mode::Top, Emit::Two(Row::Add(14), Row::Echo(21, 25))))
        ));
        assert!(matches!(
            step(&Mode::Value(Some(5)), Kind::Plus, 7, 8),
            Ok((Mode::Operand(Some(7), None), Emit::One(Row::Add(5))))
        ));
        assert!(size_of::<Row>() <= 3 * size_of::<usize>());
    }

    #[test]
    fn malformed_spans_and_missing_operands() {
        for (start, stop) in [(0, 0), (3, 5), (usize::MAX, 0), (usize::MAX, usize::MAX)] {
            assert!(matches!(
                step(&Mode::Operand(None, None), Kind::Integer, start, stop),
                Err(Expected::Integer)
            ));
            for kind in [Kind::Star, Kind::Plus] {
                assert!(matches!(
                    step(&Mode::Value(None), kind, start, stop),
                    Err(Expected::OperatorOrEnd)
                ));
            }
        }
        assert!(matches!(
            step(&Mode::Operand(None, None), Kind::Semicolon, 3, 5),
            Err(Expected::Integer)
        ));
        assert!(matches!(
            step(&Mode::Top, Kind::Integer, 3, 4),
            Err(Expected::Statement)
        ));
    }
}
