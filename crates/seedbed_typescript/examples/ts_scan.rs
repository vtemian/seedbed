#[path = "ts_scan/tree.rs"]
mod tree;

use std::env;
use std::io::{self, Write};
use std::mem::discriminant;
use std::str::FromStr;

use seedbed_typescript::{
    Goal, LexError, MAX_DEPTH, Mode, Token, TokenKind, TriviaKind, scan,
    scan_line_terminator_sequence,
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

fn lex_error(error: LexError) -> (&'static str, usize) {
    match error {
        LexError::InvalidPosition { offset } => ("invalidPosition", offset),
        LexError::InvalidUtf8 { offset } => ("invalidUtf8", offset),
        LexError::UnexpectedByte { offset } => ("unexpectedByte", offset),
        LexError::UnterminatedComment { offset } => ("unterminatedComment", offset),
        LexError::UnterminatedRegex { offset } => ("unterminatedRegex", offset),
        LexError::LeadingZero { offset } => ("leadingZero", offset),
    }
}

fn scan_row(result: Result<&Token, &LexError>, goal: Goal) -> io::Result<String> {
    let token = match result {
        Ok(token) => token,
        Err(error) => {
            let (kind, offset) = lex_error(*error);
            return Ok(["error", kind, &offset.to_string()].join("\t"));
        }
    };
    if discriminant(&token.goal) != discriminant(&goal) {
        return Err(io::Error::other("scan returned a different lexical goal"));
    }
    let mut trivia = Vec::new();
    for item in &token.leading {
        let (kind, suffix) = match item.kind {
            TriviaKind::Space => ("space", ""),
            TriviaKind::LineComment => ("lineComment", ""),
            TriviaKind::LineTerminator => ("lineTerminator", ""),
            TriviaKind::BlockComment { has_line_break } => {
                ("blockComment", if has_line_break { ":1" } else { ":0" })
            }
        };
        let start = item.span.start.to_string();
        let stop = item.span.stop.to_string();
        trivia.push([kind, "@", &start, ":", &stop, suffix].concat());
    }
    Ok([
        name(token.kind),
        &token.span.start.to_string(),
        &token.span.stop.to_string(),
        if token.preceding_line_break() {
            "1"
        } else {
            "0"
        },
        &trivia.join(","),
    ]
    .join("\t"))
}

fn main() -> io::Result<()> {
    if env::args_os().skip(1).eq(["depth"]) {
        return writeln!(io::stdout().lock(), "{MAX_DEPTH}");
    }
    let scan_mode = env::args_os().skip(1).eq(["scan"]);
    let rule = env::args_os().skip(1).eq(["rule"]);
    if !scan_mode && !rule && env::args_os().skip(1).ne(["line"]) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: ts_scan line|scan|rule|depth",
        ));
    }
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let line = line?;
        let mut fields = line.split(' ');
        let request = if scan_mode || rule {
            let mode = match fields.next() {
                Some("ts") => Mode::Ts,
                Some("tsx") => Mode::Tsx,
                _ => return Err(io::ErrorKind::InvalidData.into()),
            };
            Some((mode, fields.next().ok_or(io::ErrorKind::InvalidData)?))
        } else {
            None
        };
        let pos = decimal(fields.next().ok_or(io::ErrorKind::InvalidData)?)?;
        let bytes = fields.map(decimal).collect::<io::Result<Vec<u8>>>()?;
        let row = if let Some((mode, name)) = request {
            if rule {
                tree::rule_row(&bytes, pos, mode, name)?
            } else {
                let goal = match name {
                    "normal" => Goal::Normal,
                    "regex" => Goal::Regex,
                    "typeDelimiter" => Goal::TypeDelimiter,
                    "jsxTag" => Goal::JsxTag,
                    _ => return Err(io::ErrorKind::InvalidData.into()),
                };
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
