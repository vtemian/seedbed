use std::io::{self, Read, Write};

use seedbed_rust::{
    CommentStyle, InitialError, InitialTerminal, LexIssue, Token, TokenKind, parse_initial,
    token_span, tokenize_initial,
};

fn kind(k: &TokenKind) -> &'static str {
    match k {
        TokenKind::Bom => "bom",
        TokenKind::Shebang => "shebang",
        TokenKind::Whitespace => "whitespace",
        TokenKind::Line(CommentStyle::Ordinary) => "line",
        TokenKind::Line(CommentStyle::Inner) => "line_inner",
        TokenKind::Line(CommentStyle::Outer) => "line_outer",
        TokenKind::Block(CommentStyle::Ordinary) => "block",
        TokenKind::Block(CommentStyle::Inner) => "block_inner",
        TokenKind::Block(CommentStyle::Outer) => "block_outer",
        TokenKind::Word => "word",
        TokenKind::OpenParen => "open_paren",
        TokenKind::CloseParen => "close_paren",
        TokenKind::OpenBracket => "open_bracket",
        TokenKind::CloseBracket => "close_bracket",
        TokenKind::OpenBrace => "open_brace",
        TokenKind::CloseBrace => "close_brace",
        TokenKind::Eof => "eof",
    }
}

fn expected(want: &InitialTerminal) -> &'static str {
    match want {
        InitialTerminal::KeywordFn => "keyword_fn",
        InitialTerminal::NameMain => "name_main",
        InitialTerminal::OpenParen => "open_paren",
        InitialTerminal::CloseParen => "close_paren",
        InitialTerminal::OpenBrace => "open_brace",
        InitialTerminal::CloseBrace => "close_brace",
        InitialTerminal::Eof => "eof",
    }
}

fn issue(error: &LexIssue) -> &'static str {
    match error {
        LexIssue::BareCr => "bare_cr",
        LexIssue::Unterminated(CommentStyle::Ordinary) => "unterminated",
        LexIssue::Unterminated(CommentStyle::Inner) => "unterminated_inner",
        LexIssue::Unterminated(CommentStyle::Outer) => "unterminated_outer",
        LexIssue::InvalidUtf8 => "invalid_utf8",
        LexIssue::Unsupported => "unsupported",
        LexIssue::SourceTooLong => "source_too_long",
        LexIssue::TokenLimit => "token_limit",
    }
}

fn stream<W: Write>(out: &mut W, tokens: &[Token]) -> io::Result<()> {
    for (i, token) in tokens.iter().enumerate() {
        let (lo, hi) = token_span(tokens, i).ok_or(io::ErrorKind::InvalidData)?;
        writeln!(out, "{} {lo} {hi}", kind(&token.kind))?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let limit = match args.next() {
        Some(value) => value.parse().map_err(|_| io::ErrorKind::InvalidInput)?,
        None => usize::MAX,
    };
    if args.next().is_some() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    let mut src = Vec::new();
    io::stdin().read_to_end(&mut src)?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    match parse_initial(&src, limit) {
        Ok(file) => {
            stream(&mut out, &file.tokens)?;
            let item = &file.item;
            for (name, span) in [
                ("file", &file.span()),
                ("item", &item.span()),
                ("keyword", &item.keyword),
                ("name", &item.name),
                ("parameters", &item.parameters),
                ("body", &item.body),
                ("end", &file.eof),
            ] {
                writeln!(out, "{name} {} {}", span.start, span.stop)?;
            }
        }
        Err(InitialError::Expected(want, s)) => {
            let tokens = tokenize_initial(&src, limit).map_err(|_| io::ErrorKind::InvalidData)?;
            stream(&mut out, &tokens)?;
            writeln!(out, "expected_{} {} {}", expected(&want), s.start, s.stop)?;
        }
        Err(InitialError::Lexical(e)) => {
            writeln!(out, "{} {} {}", issue(&e.issue), e.start, e.stop)?;
        }
        Err(InitialError::InvalidStream) => return Err(io::ErrorKind::InvalidData.into()),
    }
    out.flush()
}
