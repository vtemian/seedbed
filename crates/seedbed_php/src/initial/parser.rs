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

pub enum Mode {
    Top,
    Operand(Option<usize>, Option<usize>),
    Value(Option<usize>),
}

pub enum Emit {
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

pub fn transition(mode: &Mode, start: usize, token: &Token) -> Result<(Mode, Emit), Expected> {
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

#[cfg(test)]
mod tests {
    use super::{Emit, Expected, Kind, Mode, Row, Token, transition};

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
