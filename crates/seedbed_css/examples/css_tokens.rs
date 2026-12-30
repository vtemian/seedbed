use std::io::{self, Read, Write};

use seedbed_css::{CssKind, tokenize};

fn name(kind: CssKind) -> &'static str {
    match kind {
        CssKind::Bom => "BOM",
        CssKind::Whitespace => "Whitespace",
        CssKind::Comment => "Comment",
        CssKind::Ident => "Ident",
        CssKind::Function => "Function",
        CssKind::AtKeyword => "AtKeyword",
        CssKind::Hash => "Hash",
        CssKind::IdHash => "IdHash",
        CssKind::String => "String",
        CssKind::BadString => "BadString",
        CssKind::Url => "URL",
        CssKind::BadUrl => "BadURL",
        CssKind::Delim => "Delim",
        CssKind::Number => "Number",
        CssKind::Percentage => "Percentage",
        CssKind::Dimension => "Dimension",
        CssKind::Cdo => "CDO",
        CssKind::Cdc => "CDC",
        CssKind::Colon => "Colon",
        CssKind::Semicolon => "Semicolon",
        CssKind::Comma => "Comma",
        CssKind::OpenParen => "OpenParen",
        CssKind::CloseParen => "CloseParen",
        CssKind::OpenBracket => "OpenSquare",
        CssKind::CloseBracket => "CloseSquare",
        CssKind::OpenBrace => "OpenCurly",
        CssKind::CloseBrace => "CloseCurly",
        CssKind::Eof => "EOF",
    }
}

fn main() -> io::Result<()> {
    let mut batch = Vec::new();
    io::stdin().read_to_end(&mut batch)?;
    let mut rest = batch.as_slice();
    let mut out = io::BufWriter::new(io::stdout().lock());
    while !rest.is_empty() {
        let (size, body) = rest.split_first_chunk().ok_or(io::ErrorKind::InvalidData)?;
        let n =
            usize::try_from(u32::from_be_bytes(*size)).map_err(|_| io::ErrorKind::InvalidData)?;
        let (source, tail) = body.split_at_checked(n).ok_or(io::ErrorKind::InvalidData)?;
        for t in tokenize(source) {
            writeln!(out, "{} {} {}", name(t.kind), t.start, t.stop)?;
        }
        rest = tail;
    }
    out.flush()
}
