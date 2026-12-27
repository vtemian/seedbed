use seedbed_rules::{Diagnostic, Number, Report};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Piece {
    Text(String),
    Line(String),
    AboveMaximum,
    BelowMinimum,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Shape(Vec<Piece>);

fn split_digits(text: &str) -> (&str, &str) {
    let end = text
        .find(|next: char| !next.is_ascii_digit())
        .unwrap_or(text.len());
    text.split_at(end)
}

fn without_line<'key>(rest: &'key str, before: &str) -> &'key str {
    match rest.strip_prefix(before).map(split_digits) {
        Some((digits, after)) if !digits.is_empty() => after,
        Some(_) | None => rest,
    }
}

impl Shape {
    pub(super) fn of(report: &Report, found: &Diagnostic) -> (Self, u64) {
        let mut pieces = vec![Piece::Text(format!("{}::", report.path(found.path)))];
        let mut excess = 0;
        let mut read = 0;
        let text = |from, to| found.message.get(from..to).unwrap_or_default();
        for mark in &found.marks {
            pieces.push(Piece::Text(text(read, mark.range.start).to_owned()));
            read = mark.range.end;
            let number = text(mark.range.start, mark.range.end);
            let piece = match mark.number {
                Number::Line => {
                    let before = number.trim_end_matches(|last: char| last.is_ascii_digit());
                    Piece::Line(before.to_owned())
                }
                Number::AboveMaximum => Piece::AboveMaximum,
                Number::BelowMinimum => Piece::BelowMinimum,
            };
            excess = piece.excess(number.parse().unwrap_or(0)).unwrap_or(excess);
            pieces.push(piece);
        }
        pieces.push(Piece::Text(text(read, found.message.len()).to_owned()));
        (Self(pieces), excess)
    }

    pub(super) fn start(&self) -> String {
        let texts = self.0.iter().map_while(|piece| match piece {
            Piece::Text(text) => Some(text.as_str()),
            Piece::Line(_) | Piece::AboveMaximum | Piece::BelowMinimum => None,
        });
        texts.collect()
    }

    pub(super) fn read(&self, key: &str) -> Option<u64> {
        let mut excess = 0;
        let mut rest = key;
        for piece in &self.0 {
            rest = match piece {
                Piece::Text(text) => rest.strip_prefix(text.as_str())?,
                Piece::Line(before) => without_line(rest, before),
                Piece::AboveMaximum | Piece::BelowMinimum => {
                    let (digits, after) = split_digits(rest);
                    excess = piece.excess(digits.parse().ok()?)?;
                    after
                }
            };
        }
        rest.is_empty().then_some(excess)
    }

    pub(super) fn key(&self, excess: u64) -> String {
        let mut key = String::new();
        for piece in &self.0 {
            match piece {
                Piece::Text(text) => key.push_str(text),
                Piece::Line(_) => {}
                Piece::AboveMaximum | Piece::BelowMinimum => {
                    let number = piece.excess(excess).map(|number| number.to_string());
                    key.push_str(&number.unwrap_or_default());
                }
            }
        }
        key
    }
}

impl Piece {
    fn excess(&self, number: u64) -> Option<u64> {
        match self {
            Self::AboveMaximum => Some(number),
            Self::BelowMinimum => Some(u64::MAX - number),
            Self::Text(_) | Self::Line(_) => None,
        }
    }
}
