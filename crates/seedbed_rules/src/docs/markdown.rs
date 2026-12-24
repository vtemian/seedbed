#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Line<'text> {
    pub(super) number: usize,
    pub(super) text: &'text str,
    pub(super) fenced: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Piece<'text> {
    pub(super) column: usize,
    pub(super) text: &'text str,
}

const BYTE_ORDER_MARK: char = '\u{feff}';

#[derive(Clone, Copy)]
struct Fence {
    mark: char,
    length: usize,
}

impl Fence {
    fn opening(text: &str) -> Option<Self> {
        let rest = text.trim_start();
        let mark = rest
            .chars()
            .next()
            .filter(|mark| matches!(mark, '`' | '~'))?;
        let length = run(rest, mark);
        let info = rest.get(length..).unwrap_or_default();
        let clean = mark == '~' || !info.contains('`');
        (length >= 3 && clean).then_some(Self { mark, length })
    }

    fn is_closed_by(self, text: &str) -> bool {
        let rest = text.trim_start();
        let length = run(rest, self.mark);
        length >= self.length && rest.get(length..).unwrap_or_default().trim().is_empty()
    }
}

fn run(text: &str, mark: char) -> usize {
    text.len() - text.trim_start_matches(mark).len()
}

pub(super) fn lines(text: &str) -> Vec<Line<'_>> {
    let text = text.strip_prefix(BYTE_ORDER_MARK).unwrap_or(text);
    let mut open: Option<Fence> = None;
    let numbered = text.lines().enumerate();
    numbered
        .map(|(at, text)| {
            let fenced = if let Some(fence) = open {
                open = (!fence.is_closed_by(text)).then_some(fence);
                true
            } else {
                open = Fence::opening(text);
                open.is_some()
            };
            Line {
                number: at + 1,
                text,
                fenced,
            }
        })
        .collect()
}

impl<'text> Line<'text> {
    pub(super) fn heading(&self, level: usize) -> Option<Piece<'text>> {
        let marks = run(self.text, '#');
        let rest = self.text.get(marks..).filter(|_| marks == level)?;
        let title = rest.strip_prefix(' ')?.trim_start();
        let offset = self.text.len() - title.len();
        Some(Piece {
            column: self.column_of(offset),
            text: title.trim_end(),
        })
    }

    pub(super) fn spans(&self) -> Vec<Piece<'text>> {
        let mut found = Vec::new();
        let mut at = 0;
        while let Some(open) = self.ticks(at) {
            let from = open.start + open.length;
            let Some(close) = self.closing(from, open.length) else {
                at = from;
                continue;
            };
            found.push(Piece {
                column: self.column_of(open.start),
                text: self.text.get(from..close).unwrap_or_default(),
            });
            at = close + open.length;
        }
        found
    }

    fn ticks(&self, from: usize) -> Option<Ticks> {
        let start = from + self.text.get(from..)?.find('`')?;
        let length = run(self.text.get(start..)?, '`');
        Some(Ticks { start, length })
    }

    fn closing(&self, from: usize, length: usize) -> Option<usize> {
        let mut at = from;
        while let Some(ticks) = self.ticks(at) {
            if ticks.length == length {
                return Some(ticks.start);
            }
            at = ticks.start + ticks.length;
        }
        None
    }

    pub(super) fn links(&self) -> Vec<Piece<'text>> {
        self.text
            .match_indices("](")
            .filter_map(|(at, _)| self.target(at + 2))
            .collect()
    }

    fn target(&self, from: usize) -> Option<Piece<'text>> {
        let rest = self.text.get(from..)?;
        let (offset, text) = if let Some(inside) = rest.strip_prefix('<') {
            (from + 1, inside.split_once('>')?.0)
        } else {
            let (inside, _) = rest.split_once(')')?;
            (from, inside.split_whitespace().next()?)
        };
        Some(Piece {
            column: self.column_of(offset),
            text,
        })
    }

    pub(super) fn column_of(&self, offset: usize) -> usize {
        self.text
            .get(..offset)
            .map_or(1, |before| before.chars().count() + 1)
    }
}

#[derive(Clone, Copy)]
struct Ticks {
    start: usize,
    length: usize,
}

#[cfg(test)]
mod tests {
    use super::{Line, Piece, lines};

    fn line(text: &str) -> Line<'_> {
        lines(text)[0]
    }

    fn texts<'text>(pieces: &[Piece<'text>]) -> Vec<(usize, &'text str)> {
        pieces
            .iter()
            .map(|piece| (piece.column, piece.text))
            .collect()
    }

    #[test]
    fn numbers_lines_across_line_endings_and_a_byte_order_mark() {
        let found = lines("\u{feff}# a\r\nb\nc");
        let shown: Vec<_> = found.iter().map(|line| (line.number, line.text)).collect();
        assert_eq!(shown, [(1, "# a"), (2, "b"), (3, "c")]);
    }

    #[test]
    fn marks_fenced_lines_and_their_fences() {
        let found = lines("a\n```sh\nb\n~~~\n```\nc\n  ~~~~\n```\n~~~\n~~~~\nd\n``` x ``` y\ne");
        let fenced: Vec<_> = found.iter().map(|line| line.fenced).collect();
        assert_eq!(
            fenced,
            [
                false, true, true, true, true, false, true, true, true, true, false, false, false
            ]
        );
    }

    #[test]
    fn reads_headings_of_one_level() {
        assert_eq!(
            line("## Context  ")
                .heading(2)
                .map(|found| (found.column, found.text)),
            Some((4, "Context"))
        );
        assert_eq!(line("### Context").heading(2), None);
        assert_eq!(line("##Context").heading(2), None);
        assert_eq!(
            line("#  Title").heading(1).map(|found| found.text),
            Some("Title")
        );
    }

    #[test]
    fn pairs_backtick_runs_of_the_same_length() {
        assert_eq!(
            texts(&line("é `a` and ``b ` c`` `d").spans()),
            [(3, "a"), (11, "b ` c")]
        );
        assert!(line("```").spans().is_empty());
    }

    #[test]
    fn reads_link_targets() {
        assert_eq!(
            texts(&line("[x](a/b.md#c) ![y](<d e.png> \"t\") [z] (no)").links()),
            [(5, "a/b.md#c"), (21, "d e.png")]
        );
    }
}
