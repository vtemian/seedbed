use std::collections::BTreeMap;
use std::iter::repeat_n;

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Span {
    pub(super) number: usize,
    pub(super) column: usize,
    pub(super) ticks: usize,
    pub(super) text: String,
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

    fn runs_into(&self, next: &Line<'_>) -> bool {
        !(self.fenced || next.fenced || self.is_blank() || next.is_blank())
            && !(self.stands_alone() || next.stands_alone() || next.starts_an_item())
    }

    fn is_blank(&self) -> bool {
        self.text
            .trim_start_matches([' ', '\t', '>'])
            .trim()
            .is_empty()
    }

    fn stands_alone(&self) -> bool {
        let text = self.text.trim_start();
        let marks = run(text, '#');
        let rest = text.get(marks..).unwrap_or_default();
        let is_heading = (1..=6).contains(&marks) && (rest.is_empty() || rest.starts_with(' '));
        is_heading || text.starts_with('|')
    }

    fn starts_an_item(&self) -> bool {
        let text = self.text.trim_start();
        let numbered = text.trim_start_matches(|found: char| found.is_ascii_digit());
        let after_number = (numbered.len() < text.len())
            .then(|| numbered.strip_prefix(['.', ')']))
            .flatten();
        let marker = text.strip_prefix(['-', '*', '+']).or(after_number);
        marker.is_some_and(|rest| rest.starts_with(' '))
    }

    pub(super) fn without_code(&self) -> String {
        let mut shown = String::new();
        let mut at = 0;
        for (open, close) in pairs(&ticks_of(&[*self])) {
            let from = open.start + open.length - open.opens;
            let to = close.start + close.length;
            shown.push_str(self.text.get(at..from).unwrap_or_default());
            shown.extend(repeat_n(' ', to - from));
            at = to;
        }
        shown.push_str(self.text.get(at..).unwrap_or_default());
        shown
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
    line: usize,
    number: usize,
    start: usize,
    length: usize,
    opens: usize,
    column: usize,
}

pub(super) fn spans(lines: &[Line<'_>]) -> Vec<Span> {
    let mut found = Vec::new();
    for block in lines.chunk_by(|previous, next| previous.runs_into(next)) {
        pair(block, &ticks_of(block), &mut found);
    }
    found
}

fn ticks_of(block: &[Line<'_>]) -> Vec<Ticks> {
    let mut found = Vec::new();
    for (line, held) in block.iter().enumerate() {
        let mut at = 0;
        let mut column = 1;
        while let Some(offset) = held.text.get(at..).and_then(|rest| rest.find('`')) {
            let start = at + offset;
            let before = held.text.get(..start).unwrap_or_default();
            let slashes = before.len() - before.trim_end_matches('\\').len();
            let length = run(held.text.get(start..).unwrap_or_default(), '`');
            column += held.text.get(at..start).unwrap_or_default().chars().count();
            found.push(Ticks {
                line,
                number: held.number,
                start,
                length,
                opens: length - slashes % 2,
                column,
            });
            column += length;
            at = start + length;
        }
    }
    found
}

fn pair(block: &[Line<'_>], ticks: &[Ticks], found: &mut Vec<Span>) {
    found.extend(pairs(ticks).into_iter().map(|(open, close)| Span {
        number: open.number,
        column: open.column + open.length - open.opens,
        ticks: open.opens,
        text: between(block, open, close),
    }));
}

fn pairs(ticks: &[Ticks]) -> Vec<(Ticks, Ticks)> {
    let closers = closers(ticks);
    let mut found = Vec::new();
    let mut at = 0;
    while let Some(open) = ticks.get(at) {
        let closer = closers.get(at).copied().flatten();
        let Some((last, close)) = closer.and_then(|last| Some((last, ticks.get(last)?))) else {
            at += 1;
            continue;
        };
        found.push((*open, *close));
        at = last + 1;
    }
    found
}

fn closers(ticks: &[Ticks]) -> Vec<Option<usize>> {
    let mut later: BTreeMap<usize, usize> = BTreeMap::new();
    let mut closers = vec![None; ticks.len()];
    for (at, (run, closer)) in ticks.iter().zip(&mut closers).enumerate().rev() {
        *closer = later.get(&run.opens).copied();
        later.insert(run.length, at);
    }
    closers
}

fn between(block: &[Line<'_>], open: Ticks, close: Ticks) -> String {
    let held = block
        .iter()
        .enumerate()
        .take(close.line + 1)
        .skip(open.line);
    let parts: Vec<&str> = held
        .map(|(at, line)| {
            let from = if at == open.line {
                open.start + open.length
            } else {
                0
            };
            let to = if at == close.line {
                close.start
            } else {
                line.text.len()
            };
            line.text.get(from..to).unwrap_or_default()
        })
        .collect();
    parts.join(" ")
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::{Line, Piece, Span, lines, spans};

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

    fn spanned(text: &str) -> Vec<(usize, usize, String)> {
        spans(&lines(text))
            .into_iter()
            .map(
                |Span {
                     number,
                     column,
                     text,
                     ..
                 }| (number, column, text),
            )
            .collect()
    }

    fn held(number: usize, column: usize, text: &str) -> (usize, usize, String) {
        (number, column, text.to_owned())
    }

    #[test]
    fn carries_a_span_across_a_line_end_but_not_a_blank_line() {
        assert_eq!(
            spanned("a `b\r\nc` `d`"),
            [held(1, 3, "b c"), held(2, 4, "d")]
        );
        assert_eq!(spanned("a `\n\n`b`"), [held(3, 1, "b")]);
        assert_eq!(spanned("> a `\n>\n> `b`"), [held(3, 3, "b")]);
        assert_eq!(spanned("1. a `\n2. `b`"), [held(2, 4, "b")]);
    }

    #[test]
    fn takes_an_escaped_backtick_as_text_outside_a_span() {
        assert_eq!(spanned("\\` `a`"), [held(1, 4, "a")]);
        assert_eq!(
            spanned("\\`` x` `a\\`"),
            [held(1, 3, " x"), held(1, 8, "a\\")]
        );
        assert_eq!(spanned("\\\\`a`"), [held(1, 3, "a")]);
    }

    #[test]
    fn pairs_backtick_runs_of_the_same_length() {
        assert_eq!(
            spanned("é `a` and ``b ` c`` `d"),
            [held(1, 3, "a"), held(1, 11, "b ` c")]
        );
        assert!(spanned("```").is_empty());
    }

    #[test]
    fn pairs_the_spans_of_a_long_line_in_linear_time() {
        let text = "`a` ".repeat(300_000);
        let began = Instant::now();
        assert_eq!(spanned(&text).len(), 300_000);
        assert!(began.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn reads_link_targets() {
        assert_eq!(
            texts(&line("[x](a/b.md#c) ![y](<d e.png> \"t\") [z] (no)").links()),
            [(5, "a/b.md#c"), (21, "d e.png")]
        );
    }
}
