use std::io::{self, BufRead, Read, Write};

use seedbed_typescript::ParseError;
use seedbed_typescript::full::javascript::checked::{self, Error};
use seedbed_typescript::full::javascript::{FileKind, SourceType, of_name};
use seedbed_typescript::full::{StageError, sufficient_depth};

struct Source {
    kind: FileKind,
    goal: SourceType,
    bytes: Vec<u8>,
}

fn next<R: BufRead>(input: &mut R) -> io::Result<Option<Source>> {
    let mut line = String::new();
    if input.read_line(&mut line)? == 0 {
        return Ok(None);
    }
    let invalid = io::ErrorKind::InvalidData;
    let header = line.strip_suffix('\n').ok_or(invalid)?;
    let (path, rest) = header.split_once('\t').ok_or(invalid)?;
    let kind = of_name(path.as_bytes()).ok_or(invalid)?;
    let (goal, size) = rest.split_once('\t').ok_or(invalid)?;
    let goal = match goal {
        "script" => SourceType::Script,
        "module" => SourceType::Module,
        _ => return Err(invalid.into()),
    };
    let length = super::decimal::<u64>(size)?;
    let mut bytes = Vec::new();
    let mut body = input.take(length);
    body.read_to_end(&mut bytes)?;
    if body.limit() != 0 {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(Some(Source { kind, goal, bytes }))
}

fn failure(error: &Error) -> String {
    match error {
        Error::Violation(issue) => {
            let span = issue.span;
            format!("check\t{}\t{}\t{}", issue.priority, span.start, span.stop)
        }
        Error::Capacity => String::from("limit\tnesting"),
        Error::File(StageError::Pending(_)) => String::from("pending"),
        Error::File(StageError::Parse(reason)) => match reason {
            ParseError::Lexical(e) => {
                let (name, offset) = super::lex_error(*e);
                format!("lexical\t{name}\t{offset}")
            }
            ParseError::SyntaxError { offset } => format!("syntax\t{offset}"),
            ParseError::Miss => String::from("miss"),
            ParseError::Exhausted => String::from("limit\tdepth"),
            ParseError::TooLarge => String::from("limit\tsize"),
        },
    }
}

fn verdict(source: &Source, depth: usize, limit: usize) -> String {
    match checked::read(&source.bytes, source.kind, source.goal, depth, limit) {
        Ok(file) => format!("ok\t{}\t{}", file.eof().stop, file.trace().checkpoint()),
        Err(error) => failure(&error),
    }
}

fn run<R: BufRead, W: Write>(mut input: R, mut output: W) -> io::Result<()> {
    while let Some(source) = next(&mut input)? {
        let answer = match sufficient_depth(source.bytes.len()) {
            Some(depth) => verdict(&source, depth, usize::MAX),
            None => String::from("limit\tsize"),
        };
        writeln!(output, "{answer}")?;
    }
    output.flush()
}

pub(super) fn rows() -> io::Result<()> {
    run(io::stdin().lock(), io::BufWriter::new(io::stdout().lock()))
}

#[cfg(test)]
mod tests {
    use super::{FileKind, Source, SourceType, run, verdict};
    use std::io::ErrorKind;

    fn batch(data: &[u8]) -> String {
        let mut bytes = Vec::new();
        run(data, &mut bytes).unwrap();
        String::from_utf8(bytes).unwrap()
    }

    #[test]
    fn bodies_keep_exact_bytes_and_file_goals() {
        let input = concat!(
            "a.js\tscript\t0\n",
            "b.mjs\tscript\t10\nawait /x/g",
            "c.cjs\tmodule\t10\nawait /x/g",
            "d.jsx\tscript\t4\n<A/>",
            "e.js\tmodule\t4\n<A/>",
            "f.js\tscript\t5\nπ;\r\n",
        );
        assert_eq!(
            batch(input.as_bytes()),
            "ok\t0\t1\nok\t10\t3\nok\t10\t6\nok\t4\t5\nsyntax\t0\nok\t5\t3\n"
        );
    }

    #[test]
    fn rejection_phases_and_utf8_positions_are_distinct() {
        assert_eq!(
            batch(b"x.js\tscript\t2\nx\xff"),
            "lexical\tinvalidUtf8\t1\n"
        );
        let text = "const 𐐀: T = 1";
        let data = format!("x.jsx\tmodule\t{}\n{text}", text.len());
        assert_eq!(batch(data.as_bytes()), "syntax\t11\n");
        let source = Source {
            kind: FileKind::Js,
            goal: SourceType::Module,
            bytes: b"import type X from 'm'".to_vec(),
        };
        assert_eq!(verdict(&source, 128, 3), "check\t352\t0\t22");
        assert_eq!(verdict(&source, 128, 2), "limit\tnesting");
        assert_eq!(verdict(&source, 0, 3), "limit\tdepth");
    }

    #[test]
    fn invalid_headers_and_short_bodies_fail_the_batch() {
        for line in [
            "x.ts\tscript\t0\n",
            "x.js\tauto\t0\n",
            "x.js\tscript\t-1\n",
            "x.js\tmodule\t0",
        ] {
            let error = run(line.as_bytes(), Vec::new()).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::InvalidData);
        }
        let error = run("x.js\tscript\t3\na".as_bytes(), Vec::new()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::UnexpectedEof);
    }
}
