use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::parse;
use crate::token::{Token, TokenKind};
use crate::tree::Tree;

const MAX_INT_DIGITS: usize = 4300;

#[derive(Clone, Copy)]
struct Prefix {
    quote_at: usize,
    raw: bool,
    bytes: bool,
}

#[derive(Clone, Copy)]
struct Run {
    open: bool,
    bytes: bool,
}

#[derive(Clone, Copy)]
struct Bang {
    waiting: bool,
    stop: usize,
}

struct Nest {
    raws: Vec<bool>,
    depth: usize,
}

#[derive(Clone, Copy)]
enum Escape {
    Next(usize),
    Invalid,
}

#[derive(Clone, Copy)]
enum Scan {
    Clean,
    Bad(usize),
}

#[derive(Clone, Copy)]
enum Digits {
    NotDecimal,
    Decimal { count: usize, nonzero: bool },
}

pub fn parse_checked(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError> {
    let tree = parse(source, tokens)?;
    check(source, tokens)?;
    Ok(tree)
}

pub fn check(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    check_mixed_bytes(source, tokens)?;
    check_conversions(source, tokens)?;
    check_escapes(source, tokens)?;
    check_int_digits(source, tokens)
}

fn refuse(offset: usize) -> ParseError {
    ParseError::InvalidSyntax { offset }
}

fn byte_at(source: &[u8], pos: usize) -> u8 {
    if pos < source.len() { source[pos] } else { 0 }
}

fn is_significant(kind: TokenKind) -> bool {
    kind != TokenKind::Comment
        && kind != TokenKind::NonLogicalNewline
        && kind != TokenKind::ByteOrderMark
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_digit"
)]
fn is_digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9')
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_hexdigit"
)]
fn is_hex_digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F')
}

fn is_quote(byte: u8) -> bool {
    byte == b'\'' || byte == b'"'
}

fn string_prefix(source: &[u8], start: usize, end: usize) -> Prefix {
    let mut pos = start;
    let mut raw = false;
    let mut bytes = false;
    while pos < end && !is_quote(byte_at(source, pos)) {
        let letter = byte_at(source, pos);
        if letter == b'r' || letter == b'R' {
            raw = true;
        }
        if letter == b'b' || letter == b'B' {
            bytes = true;
        }
        pos += 1;
    }
    Prefix {
        quote_at: pos,
        raw,
        bytes,
    }
}

fn is_string_start(kind: TokenKind) -> bool {
    kind == TokenKind::String || kind == TokenKind::FstringStart || kind == TokenKind::TstringStart
}

fn is_string_end(kind: TokenKind) -> bool {
    kind == TokenKind::String || kind == TokenKind::FstringEnd || kind == TokenKind::TstringEnd
}

fn is_bytes_literal(source: &[u8], tok: Token) -> bool {
    tok.kind == TokenKind::String && string_prefix(source, tok.range.start, tok.range.end).bytes
}

fn mixed_step(source: &[u8], tok: Token, run: Run) -> Result<Run, ParseError> {
    if !is_significant(tok.kind) {
        return Ok(run);
    }
    let bytes = is_bytes_literal(source, tok);
    if run.open && is_string_start(tok.kind) && run.bytes != bytes {
        return Err(refuse(tok.range.start));
    }
    Ok(Run {
        open: is_string_end(tok.kind),
        bytes,
    })
}

fn check_mixed_bytes(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    let mut run = Run {
        open: false,
        bytes: false,
    };
    let mut index = 0;
    while index < tokens.len() {
        run = mixed_step(source, tokens[index], run)?;
        index += 1;
    }
    Ok(())
}

fn all_ascii(source: &[u8], start: usize, end: usize) -> bool {
    let mut pos = start;
    while pos < end {
        if byte_at(source, pos) >= 0x80 {
            return false;
        }
        pos += 1;
    }
    true
}

fn conversion_name_ok(source: &[u8], tok: Token) -> bool {
    let start = tok.range.start;
    if !all_ascii(source, start, tok.range.end) {
        return true;
    }
    let letter = byte_at(source, start);
    tok.range.end == start + 1 && (letter == b's' || letter == b'r' || letter == b'a')
}

fn conversion_follows(source: &[u8], tok: Token, bang: Bang) -> bool {
    tok.kind == TokenKind::Name && tok.range.start == bang.stop && conversion_name_ok(source, tok)
}

fn conversion_step(source: &[u8], tok: Token, bang: Bang) -> Result<Bang, ParseError> {
    if !is_significant(tok.kind) {
        return Ok(bang);
    }
    if bang.waiting {
        if !conversion_follows(source, tok, bang) {
            return Err(refuse(tok.range.start));
        }
        return Ok(Bang {
            waiting: false,
            stop: 0,
        });
    }
    if tok.kind == TokenKind::Exclamation {
        return Ok(Bang {
            waiting: true,
            stop: tok.range.end,
        });
    }
    Ok(bang)
}

fn check_conversions(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    let mut bang = Bang {
        waiting: false,
        stop: 0,
    };
    let mut index = 0;
    while index < tokens.len() {
        bang = conversion_step(source, tokens[index], bang)?;
        index += 1;
    }
    if bang.waiting {
        return Err(refuse(source.len()));
    }
    Ok(())
}

fn hex_run(source: &[u8], from: usize, end: usize, count: usize) -> bool {
    let mut offset = 0;
    while offset < count {
        if from + offset >= end || !is_hex_digit(byte_at(source, from + offset)) {
            return false;
        }
        offset += 1;
    }
    true
}

fn unicode_range_ok(source: &[u8], from: usize) -> bool {
    let third = byte_at(source, from + 2);
    byte_at(source, from) == b'0'
        && byte_at(source, from + 1) == b'0'
        && (third == b'0' || (third == b'1' && byte_at(source, from + 3) == b'0'))
}

fn named_escape(source: &[u8], from: usize, end: usize) -> Escape {
    if from >= end || byte_at(source, from) != b'{' {
        return Escape::Invalid;
    }
    let mut pos = from + 1;
    while pos < end && byte_at(source, pos) != b'}' {
        pos += 1;
    }
    if pos < end && pos > from + 1 {
        Escape::Next(pos + 1)
    } else {
        Escape::Invalid
    }
}

fn fixed_escape(ok: bool, next: usize) -> Escape {
    if ok {
        Escape::Next(next)
    } else {
        Escape::Invalid
    }
}

fn wide_escape(source: &[u8], at: usize, end: usize) -> Escape {
    let ok = hex_run(source, at + 2, end, 8) && unicode_range_ok(source, at + 2);
    fixed_escape(ok, at + 10)
}

fn escape_step(source: &[u8], at: usize, end: usize, bytes: bool) -> Escape {
    if at + 1 >= end {
        return Escape::Next(end);
    }
    let letter = byte_at(source, at + 1);
    if letter == b'x' {
        return fixed_escape(hex_run(source, at + 2, end, 2), at + 4);
    }
    if bytes {
        return Escape::Next(at + 2);
    }
    if letter == b'u' {
        return fixed_escape(hex_run(source, at + 2, end, 4), at + 6);
    }
    if letter == b'U' {
        return wide_escape(source, at, end);
    }
    if letter == b'N' {
        return named_escape(source, at + 2, end);
    }
    Escape::Next(at + 2)
}

fn scan_escapes(source: &[u8], start: usize, end: usize, bytes: bool) -> Scan {
    let mut pos = start;
    while pos < end {
        if byte_at(source, pos) == b'\\' {
            match escape_step(source, pos, end, bytes) {
                Escape::Next(next) => pos = next,
                Escape::Invalid => return Scan::Bad(pos),
            }
        } else {
            pos += 1;
        }
    }
    Scan::Clean
}

fn quote_len(source: &[u8], quote_at: usize, end: usize) -> usize {
    let quote = byte_at(source, quote_at);
    if end >= quote_at + 6
        && byte_at(source, quote_at + 1) == quote
        && byte_at(source, quote_at + 2) == quote
    {
        3
    } else {
        1
    }
}

fn scan_result(found: Scan) -> Result<(), ParseError> {
    match found {
        Scan::Clean => Ok(()),
        Scan::Bad(offset) => Err(refuse(offset)),
    }
}

fn string_escapes(source: &[u8], tok: Token) -> Result<(), ParseError> {
    let prefix = string_prefix(source, tok.range.start, tok.range.end);
    if prefix.raw {
        return Ok(());
    }
    let quotes = quote_len(source, prefix.quote_at, tok.range.end);
    let start = prefix.quote_at + quotes;
    let end = if tok.range.end >= start + quotes {
        tok.range.end - quotes
    } else {
        start
    };
    scan_result(scan_escapes(source, start, end, prefix.bytes))
}

fn enter_string(source: &[u8], tok: Token, nest: &mut Nest) {
    let raw = string_prefix(source, tok.range.start, tok.range.end).raw;
    if nest.depth < nest.raws.len() {
        nest.raws[nest.depth] = raw;
    } else {
        nest.raws.push(raw);
    }
    nest.depth += 1;
}

fn leave_string(nest: &mut Nest) {
    if nest.depth > 0 {
        nest.depth -= 1;
    }
}

fn top_is_raw(nest: &Nest) -> bool {
    nest.depth > 0 && nest.depth <= nest.raws.len() && nest.raws[nest.depth - 1]
}

fn middle_escapes(source: &[u8], tok: Token, nest: &Nest) -> Result<(), ParseError> {
    if top_is_raw(nest) {
        return Ok(());
    }
    scan_result(scan_escapes(source, tok.range.start, tok.range.end, false))
}

fn escape_token(source: &[u8], tok: Token, nest: &mut Nest) -> Result<(), ParseError> {
    let kind = tok.kind;
    if kind == TokenKind::String {
        return string_escapes(source, tok);
    }
    if kind == TokenKind::FstringStart || kind == TokenKind::TstringStart {
        enter_string(source, tok, nest);
        return Ok(());
    }
    if kind == TokenKind::FstringEnd || kind == TokenKind::TstringEnd {
        leave_string(nest);
        return Ok(());
    }
    if kind == TokenKind::FstringMiddle || kind == TokenKind::TstringMiddle {
        return middle_escapes(source, tok, nest);
    }
    Ok(())
}

fn check_escapes(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    let mut nest = Nest {
        raws: Vec::new(),
        depth: 0,
    };
    let mut index = 0;
    while index < tokens.len() {
        escape_token(source, tokens[index], &mut nest)?;
        index += 1;
    }
    Ok(())
}

fn scan_digits(source: &[u8], start: usize, end: usize) -> Digits {
    let mut pos = start;
    let mut count = 0;
    let mut nonzero = false;
    while pos < end {
        let byte = byte_at(source, pos);
        if is_digit(byte) {
            count += 1;
            nonzero = nonzero || byte != b'0';
        } else if byte != b'_' {
            return Digits::NotDecimal;
        }
        pos += 1;
    }
    Digits::Decimal { count, nonzero }
}

fn int_digits_step(source: &[u8], tok: Token) -> Result<(), ParseError> {
    if tok.kind != TokenKind::Number {
        return Ok(());
    }
    match scan_digits(source, tok.range.start, tok.range.end) {
        Digits::NotDecimal => Ok(()),
        Digits::Decimal { count, nonzero } => {
            if count > MAX_INT_DIGITS && nonzero {
                Err(refuse(tok.range.start))
            } else {
                Ok(())
            }
        }
    }
}

fn check_int_digits(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    let mut index = 0;
    while index < tokens.len() {
        int_digits_step(source, tokens[index])?;
        index += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::{check, parse_checked};
    use crate::lexer::tokenize;

    fn refused(source: &str) -> bool {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return false;
        };
        check(source.as_bytes(), &tokens).is_err()
    }

    fn accepted(source: &str) -> bool {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return false;
        };
        parse_checked(source.as_bytes(), &tokens).is_ok()
    }

    fn digits(count: usize, digit: char) -> String {
        let mut text = String::from("x = ");
        let mut index = 0;
        while index < count {
            text.push(digit);
            index += 1;
        }
        text
    }

    #[test]
    fn mixed_bytes_and_text_are_refused() {
        assert!(refused("'a' b'b'\n"));
        assert!(refused("b'a' f'{x}'\n"));
        assert!(refused("f'{b\"x\" \"y\"}'\n"));
        assert!(refused("t'{x}' b'c'\n"));
        assert!(!refused("b'a' rb'b'\n"));
        assert!(!refused("'a' f'{x}' r'b'\n"));
        assert!(!refused("f'{b\"x\"}' 'a'\n"));
        assert!(!refused("b'a' + 'b'\n"));
        assert!(!refused("b'a'\n'b'\n"));
    }

    #[test]
    fn conversions_must_be_one_of_s_r_a_and_adjacent() {
        assert!(refused("f'{x!z}'\n"));
        assert!(refused("f'{x!rs}'\n"));
        assert!(refused("f'{x! r}'\n"));
        assert!(refused("f'{x!R}'\n"));
        assert!(refused("t'{x!z}'\n"));
        assert!(!refused("f'{x!r}'\n"));
        assert!(!refused("f'{x!s}'\n"));
        assert!(!refused("f'{x!a:>3}'\n"));
        assert!(!refused("f'{x=!r}'\n"));
        assert!(!refused("f'{x != y}'\n"));
        assert!(!refused("f'{x!\u{ff52}}'\n"));
    }

    #[test]
    fn escapes_are_checked_in_non_raw_strings() {
        assert!(refused("'\\x'\n"));
        assert!(refused("'\\x4'\n"));
        assert!(refused("'\\u12'\n"));
        assert!(refused("'\\U00110000'\n"));
        assert!(refused("'\\N'\n"));
        assert!(refused("'\\N{}'\n"));
        assert!(refused("'\\N{a'\n"));
        assert!(refused("b'\\xg'\n"));
        assert!(refused("f'{x}\\x'\n"));
        assert!(refused("f'{x:\\x}'\n"));
        assert!(refused("t'\\u12{x}'\n"));
        assert!(refused("'''\\x'''\n"));
        assert!(!refused("'\\x41'\n"));
        assert!(!refused("'\\U0010FFFF'\n"));
        assert!(!refused("'\\N{foo}'\n"));
        assert!(!refused("b'\\u12\\N'\n"));
        assert!(!refused("r'\\x'\n"));
        assert!(!refused("rb'\\x'\n"));
        assert!(!refused("'\\\\x'\n"));
        assert!(!refused("'\\ud800'\n"));
        assert!(!refused("f'\\{x}'\n"));
        assert!(!refused("rf'\\x{x}'\n"));
        assert!(!refused("f'{rf\"\\x\"}\\x41'\n"));
    }

    #[test]
    fn raw_nesting_is_per_string() {
        assert!(refused("rf'{f\"\\x\"}'\n"));
        assert!(refused("rf'{x}' f'\\x'\n"));
        assert!(!refused("f'{rf\"\\x\"}'\n"));
        assert!(!refused("f'{f\"{x}\"}\\x41'\n"));
    }

    #[test]
    fn long_decimal_integers_are_refused() {
        assert!(refused(&{
            let mut text = digits(4301, '1');
            text.push('\n');
            text
        }));
        assert!(!refused(&{
            let mut text = digits(4300, '1');
            text.push('\n');
            text
        }));
        assert!(!refused(&{
            let mut text = digits(5000, '0');
            text.push('\n');
            text
        }));
        assert!(!refused(&{
            let mut text = digits(5000, '1');
            text.push_str("j\n");
            text
        }));
    }

    #[test]
    fn accepted_files_pass_the_checks() {
        let sources: Vec<&str> = Vec::from(["x = 1_000\n", "'a' 'b'\n", "f'{x!r:>10}'\n"]);
        let mut index = 0;
        while index < sources.len() {
            assert!(accepted(sources[index]));
            index += 1;
        }
    }
}
