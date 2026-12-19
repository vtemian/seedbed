use std::env;
use std::io::{self, Write};
use std::mem::discriminant;
use std::str::FromStr;

use seedbed_typescript::{
    Goal, LexError, Mode, NodeKind, Parser, Token, TokenKind, TriviaKind, parse_type_parameter,
    scan, scan_line_terminator_sequence,
};

fn decimal<T: FromStr>(field: &str) -> io::Result<T> {
    if !field.as_bytes().iter().all(u8::is_ascii_digit) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    field.parse().map_err(|_| io::ErrorKind::InvalidData.into())
}

fn name(kind: TokenKind) -> &'static str {
    match kind {
        TokenKind::Identifier => "identifier",
        TokenKind::Integer => "integer",
        TokenKind::Regex => "regex",
        TokenKind::KwConst => "kwConst",
        TokenKind::KwIf => "kwIf",
        TokenKind::KwNumber => "kwNumber",
        TokenKind::LeftParen => "leftParen",
        TokenKind::RightParen => "rightParen",
        TokenKind::LeftBrace => "leftBrace",
        TokenKind::RightBrace => "rightBrace",
        TokenKind::Less => "less",
        TokenKind::Greater => "greater",
        TokenKind::Comma => "comma",
        TokenKind::Colon => "colon",
        TokenKind::Semicolon => "semicolon",
        TokenKind::Dot => "dot",
        TokenKind::Equal => "equal",
        TokenKind::Arrow => "arrow",
        TokenKind::Slash => "slash",
        TokenKind::RightShift => "rightShift",
        TokenKind::LessSlash => "lessSlash",
        TokenKind::Eof => "eof",
    }
}

fn scan_row(result: Result<&Token, &LexError>, goal: Goal) -> io::Result<String> {
    let token = match result {
        Ok(token) => token,
        Err(error) => {
            let (kind, offset) = match error {
                LexError::InvalidPosition { offset } => ("invalidPosition", offset),
                LexError::UnexpectedByte { offset } => ("unexpectedByte", offset),
                LexError::UnterminatedComment { offset } => ("unterminatedComment", offset),
                LexError::UnterminatedRegex { offset } => ("unterminatedRegex", offset),
                LexError::LeadingZero { offset } => ("leadingZero", offset),
            };
            return Ok(["error", kind, &offset.to_string()].join("\t"));
        }
    };
    if discriminant(&token.goal) != discriminant(&goal) {
        return Err(io::Error::other("scan returned a different lexical goal"));
    }
    let mut line_break = false;
    let mut trivia = Vec::new();
    for item in &token.leading {
        let (kind, suffix, has_break) = match item.kind {
            TriviaKind::Space => ("space", "", false),
            TriviaKind::LineComment => ("lineComment", "", false),
            TriviaKind::LineTerminator => ("lineTerminator", "", true),
            TriviaKind::BlockComment { has_line_break } => (
                "blockComment",
                if has_line_break { ":1" } else { ":0" },
                has_line_break,
            ),
        };
        line_break |= has_break;
        let start = item.span.start.to_string();
        let stop = item.span.stop.to_string();
        trivia.push([kind, "@", &start, ":", &stop, suffix].concat());
    }
    Ok([
        name(token.kind),
        &token.span.start.to_string(),
        &token.span.stop.to_string(),
        if line_break { "1" } else { "0" },
        &trivia.join(","),
    ]
    .join("\t"))
}

fn parameter_row(src: &[u8], pos: usize, mode: Mode) -> io::Result<String> {
    let mut parser = Parser::empty(mode);
    let parsed = parse_type_parameter(src, &mut parser, pos, 1)
        .map_err(|_| io::Error::other("expected a type parameter"))?;
    let invalid = io::ErrorKind::InvalidData;
    let parent = parser.arena.node(parsed.id).ok_or(invalid)?;
    let NodeKind::TypeParameter { name } = parent.kind else {
        return Err(invalid.into());
    };
    let child = parser.arena.node(name).ok_or(invalid)?;
    if !matches!(child.kind, NodeKind::Identifier)
        || parsed.span.start != parent.span.start
        || parsed.span.stop != parent.span.stop
        || parser.log.checkpoint() != 1
    {
        return Err(invalid.into());
    }
    let token = parser.log.token(0).ok_or(invalid)?;
    Ok([
        parent.span.start.to_string(),
        parent.span.stop.to_string(),
        child.span.start.to_string(),
        child.span.stop.to_string(),
        scan_row(Ok(token), Goal::Normal)?,
    ]
    .join("\t"))
}

fn main() -> io::Result<()> {
    let scan_mode = env::args_os().skip(1).eq(["scan"]);
    let parameter = env::args_os().skip(1).eq(["type_parameter"]);
    if !scan_mode && !parameter && env::args_os().skip(1).ne(["line"]) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: ts_scan line|scan|type_parameter",
        ));
    }
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let line = line?;
        let mut fields = line.split(' ');
        let request = if scan_mode || parameter {
            let mode = match fields.next() {
                Some("ts") => Mode::Ts,
                Some("tsx") => Mode::Tsx,
                _ => return Err(io::ErrorKind::InvalidData.into()),
            };
            let goal = if parameter {
                Goal::Normal
            } else {
                match fields.next() {
                    Some("normal") => Goal::Normal,
                    Some("regex") => Goal::Regex,
                    Some("typeDelimiter") => Goal::TypeDelimiter,
                    Some("jsxTag") => Goal::JsxTag,
                    _ => return Err(io::ErrorKind::InvalidData.into()),
                }
            };
            Some((mode, goal))
        } else {
            None
        };
        let pos = decimal(fields.next().ok_or(io::ErrorKind::InvalidData)?)?;
        let bytes = fields.map(decimal).collect::<io::Result<Vec<u8>>>()?;
        let row = if let Some((mode, goal)) = request {
            if parameter {
                parameter_row(&bytes, pos, mode)?
            } else {
                scan_row(scan(&bytes, pos, goal, mode).as_ref(), goal)?
            }
        } else {
            scan_line_terminator_sequence(&bytes, pos)
                .map_or_else(|| String::from("none"), |stop| stop.to_string())
        };
        output.write_all(row.as_bytes())?;
        output.write_all(b"\n")?;
    }
    output.flush()
}
