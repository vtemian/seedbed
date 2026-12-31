use alloc::vec::Vec;

use crate::error::ParseError;
use crate::lexer::{constant_letter, constant_name, conversion_letter, future_letter};
use crate::packed::PackedTokens;
use crate::parser::action::widen;
use crate::parser::{parse_significant, parse_tracked};
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use crate::tree::{
    ExceptHandler, Expr, Literal, LiteralKind, MatchCase, Mod, NodeId, NodeKind, NodeList,
    Operator, Pattern, Stmt, Tree, UnaryOperator,
};

mod unicode;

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

struct Fields {
    saved: Vec<usize>,
    level: usize,
    braces: usize,
    base: usize,
    active: bool,
    pending: bool,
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
enum StmtView {
    Expression(NodeId),
    FromImport {
        module: Option<TextRange>,
        names: NodeList,
        level: Option<u32>,
    },
    Other,
}

#[derive(Clone, Copy)]
enum ExprView {
    Constant(Literal),
    Negated(NodeId),
    Sum {
        left: NodeId,
        right: NodeId,
        start: usize,
    },
    Other,
}

#[derive(Clone, Copy)]
enum Digits {
    NotDecimal,
    Decimal { count: usize, nonzero: bool },
}

pub fn parse_checked(source: &[u8], tokens: &[Token]) -> Result<Tree, ParseError> {
    let (arena, scan) = parse_tracked(source, tokens)?;
    check_parsed(source, tokens, &arena, scan)?;
    Ok(arena)
}

pub fn parse_checked_packed(source: &[u8], tokens: PackedTokens) -> Result<Tree, ParseError> {
    parse_checked_significant(source, tokens.into_significant())
}

fn parse_checked_significant(source: &[u8], significant: Vec<Token>) -> Result<Tree, ParseError> {
    let (arena, scan, kept) = parse_significant(source, significant)?;
    check_parsed(source, &kept, &arena, scan)?;
    Ok(arena)
}

pub fn check(source: &[u8], tokens: &[Token], arena: &Tree) -> Result<(), ParseError> {
    check_parsed(source, tokens, arena, true)
}

fn check_parsed(
    source: &[u8],
    tokens: &[Token],
    arena: &Tree,
    scan: bool,
) -> Result<(), ParseError> {
    check_tokens(source, tokens)?;
    check_future_imports(source, arena)?;
    if scan {
        check_complex_parts(source, arena)
    } else {
        Ok(())
    }
}

fn check_tokens(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    if let Ok(()) = check_stream(source, tokens) {
        return Ok(());
    }
    check_literals(source, tokens)?;
    check_fields(source, tokens)
}

#[expect(
    clippy::assign_op_pattern,
    clippy::needless_bitwise_bool,
    reason = "use the same vectorizable bitwise reduction in both extracted implementations"
)]
fn ascii_span(source: &[u8], start: usize, end: usize) -> bool {
    if end > source.len() || start > end {
        return false;
    }
    let mut pos = start;
    let mut clean = true;
    while pos < end {
        clean = clean & (source[pos] < 128);
        pos += 1;
    }
    clean
}

#[cold]
#[inline(never)]
fn no_alias_span(source: &[u8], start: usize, end: usize) -> bool {
    if end > source.len() {
        return false;
    }
    let mut pos = start;
    while pos < end {
        if source[pos] >= 128 {
            let letter = constant_letter(source, pos);
            if letter.0 < 128 {
                return false;
            }
        }
        pos += 1;
    }
    true
}

fn no_alias(source: &[u8]) -> bool {
    let mut start = 0;
    while start < source.len() {
        let mut end = source.len();
        if end - start > 256 {
            end = start + 256;
        }
        if !ascii_span(source, start, end) && !no_alias_span(source, start, end) {
            return false;
        }
        start = end;
    }
    true
}

#[expect(
    clippy::inline_always,
    clippy::needless_bitwise_bool,
    reason = "keep the depth guard in the token loop and accumulate hits inside strings"
)]
#[inline(always)]
fn retry_fields(retry: bool, kind: TokenKind, depth: usize) -> bool {
    if depth > 0 {
        return retry | (kind == TokenKind::Equal);
    }
    retry
}

fn is_debug_end(kind: TokenKind) -> bool {
    kind == TokenKind::Exclamation || kind == TokenKind::Colon || kind == TokenKind::Rbrace
}

#[expect(
    clippy::inline_always,
    reason = "keep the field stack in the token loop"
)]
#[inline(always)]
fn field_step(source: &[u8], tok: Token, mut fields: Fields) -> Result<Fields, ParseError> {
    if !is_significant(tok.kind) {
        return Ok(fields);
    }
    if fields.pending && is_debug_end(tok.kind) {
        return Err(refuse(tok.range.start));
    }
    fields.pending = false;
    if tok.kind == TokenKind::Name {
        if constant_name(source, tok.range.start, tok.range.end) {
            return Err(refuse(tok.range.start));
        }
        return Ok(fields);
    }
    if tok.kind == TokenKind::FstringStart || tok.kind == TokenKind::TstringStart {
        if fields.active {
            if fields.level < fields.saved.len() {
                fields.saved[fields.level] = fields.base;
            } else {
                fields.saved.push(fields.base);
            }
            fields.level += 1;
        }
        fields.active = true;
        fields.base = fields.braces;
        return Ok(fields);
    }
    if tok.kind == TokenKind::FstringEnd || tok.kind == TokenKind::TstringEnd {
        if fields.level > 0 {
            fields.level -= 1;
            fields.base = fields.saved[fields.level];
        } else {
            fields.active = false;
        }
        return Ok(fields);
    }
    if tok.kind == TokenKind::Lbrace {
        fields.braces += 1;
        return Ok(fields);
    }
    if tok.kind == TokenKind::Rbrace {
        if fields.braces > 0 {
            fields.braces -= 1;
        }
        return Ok(fields);
    }
    if tok.kind == TokenKind::Equal && fields.active && fields.braces >= 3 {
        fields.pending = fields.base == fields.braces - 3;
    }
    Ok(fields)
}

#[expect(
    clippy::inline_always,
    clippy::needless_bitwise_bool,
    reason = "test token kind and identifier prefix together in the hot loop"
)]
#[inline(always)]
fn needs_field(source: &[u8], tok: Token, pending: bool) -> bool {
    let first = byte_at(source, tok.range.start);
    let control = matches!(
        tok.kind,
        TokenKind::Lbrace
            | TokenKind::Rbrace
            | TokenKind::FstringStart
            | TokenKind::TstringStart
            | TokenKind::FstringEnd
            | TokenKind::TstringEnd
            | TokenKind::Equal
    );
    let name = matches!(tok.kind, TokenKind::Name);
    let candidate = (first >= 128) | (first == b'N') | (first == b'T') | (first == b'F');
    pending | control | (name & candidate)
}

fn check_fields(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    let mut fields = Fields {
        saved: Vec::new(),
        level: 0,
        braces: 0,
        base: 0,
        active: false,
        pending: false,
    };
    let mut index = 0;
    while index < tokens.len() {
        let tok = tokens[index];
        if !needs_field(source, tok, fields.pending) {
            index += 1;
            continue;
        }
        fields = field_step(source, tok, fields)?;
        index += 1;
    }
    Ok(())
}

fn check_literals(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    check_mixed_bytes(source, tokens)?;
    check_conversions(source, tokens)?;
    check_escapes(source, tokens)?;
    check_int_digits(source, tokens)
}

fn needs_check(kind: TokenKind, run: Run, bang: Bang) -> bool {
    run.open
        || run.bytes
        || bang.waiting
        || matches!(
            kind,
            TokenKind::String
                | TokenKind::FstringStart
                | TokenKind::FstringMiddle
                | TokenKind::FstringEnd
                | TokenKind::TstringStart
                | TokenKind::TstringMiddle
                | TokenKind::TstringEnd
                | TokenKind::Exclamation
        )
}

fn stream_needed(tok: Token, run: Run, bang: Bang) -> bool {
    if needs_check(tok.kind, run, bang) {
        return true;
    }
    if !matches!(tok.kind, TokenKind::Number) {
        return false;
    }
    tok.range.start > tok.range.end || tok.range.end - tok.range.start > MAX_INT_DIGITS
}

#[expect(
    clippy::collapsible_if,
    reason = "use the same control flow in both extracted implementations"
)]
fn check_stream(source: &[u8], tokens: &[Token]) -> Result<(), ParseError> {
    let mut run = Run {
        open: false,
        bytes: false,
    };
    let mut bang = Bang {
        waiting: false,
        stop: 0,
    };
    let mut nest = Nest {
        raws: Vec::new(),
        depth: 0,
    };
    let mut retry = false;
    let mut index = 0;
    while index < tokens.len() {
        let tok = tokens[index];
        retry = retry_fields(retry, tok.kind, nest.depth);
        if !stream_needed(tok, run, bang) {
            index += 1;
            continue;
        }
        run = mixed_step(source, tok, run)?;
        bang = conversion_step(source, tok, bang)?;
        escape_token(source, tok, &mut nest)?;
        int_digits_step(source, tok)?;
        index += 1;
    }
    if bang.waiting {
        return Err(refuse(source.len()));
    }
    if !retry {
        if no_alias(source) {
            return Ok(());
        }
    }
    check_fields(source, tokens)
}

fn refuse(offset: usize) -> ParseError {
    ParseError::InvalidSyntax { offset }
}

fn byte_at(source: &[u8], pos: usize) -> u8 {
    if pos < source.len() { source[pos] } else { 0 }
}

fn byte_plus(source: &[u8], pos: usize, offset: usize) -> u8 {
    if offset < source.len() && pos < source.len() - offset {
        source[pos + offset]
    } else {
        0
    }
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

fn next_text_byte(source: &[u8], pos: usize, end: usize) -> usize {
    if pos < source.len() { pos + 1 } else { end }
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
        pos = next_text_byte(source, pos, end);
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
    while pos < end && pos < source.len() {
        if byte_at(source, pos) >= 0x80 {
            return false;
        }
        pos += 1;
    }
    true
}

fn conversion_name_ok(source: &[u8], tok: Token) -> bool {
    let start = tok.range.start;
    let letter = conversion_letter(source, start);
    tok.range.end > start
        && tok.range.end - start == letter.1
        && (letter.0 == b's' || letter.0 == b'r' || letter.0 == b'a')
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
    let mut pos = from;
    let mut offset = 0;
    while offset < count {
        if pos >= end || !is_hex_digit(byte_at(source, pos)) {
            return false;
        }
        pos += 1;
        offset += 1;
    }
    true
}

fn unicode_range_ok(source: &[u8], from: usize) -> bool {
    let third = byte_plus(source, from, 2);
    byte_at(source, from) == b'0'
        && byte_plus(source, from, 1) == b'0'
        && (third == b'0' || (third == b'1' && byte_plus(source, from, 3) == b'0'))
}

fn unicode_value(word: u128) -> usize {
    let b = word.to_le_bytes();
    usize::from(b[0])
        + 256 * usize::from(b[1])
        + 65_536 * usize::from(b[2])
        + 16_777_216 * usize::from(b[3] % 2)
}

fn unicode_edge(index: usize) -> usize {
    if index >= 81_920 {
        return 0;
    }
    let pages = &unicode::PAGES;
    let word = pages[index / 640][index / 5 % 128];
    unicode_value(word >> (index % 5 * 25))
}

fn unicode_move(state: usize, letter: u8) -> usize {
    if state >= 81_920 {
        return 0;
    }
    let byte = usize::from(letter);
    let key = if matches!(byte, 97..=122) {
        byte - 32
    } else {
        byte
    };
    let edge = unicode_edge(state + key);
    if edge % 256 == key { edge / 256 } else { 0 }
}

fn unicode_name(source: &[u8], start: usize, end: usize) -> bool {
    let mut state = unicode::ROOT;
    let mut pos = start;
    while pos < end {
        state = unicode_move(state, byte_at(source, pos));
        if state == 0 {
            return false;
        }
        pos += 1;
    }
    state < unicode::FIRST_NONFINAL
}

fn named_escape(source: &[u8], from: usize, end: usize) -> Escape {
    if from >= end || byte_at(source, from) != b'{' {
        return Escape::Invalid;
    }
    let start = from + 1;
    let mut pos = start;
    while pos < end && byte_at(source, pos) != b'}' {
        pos = next_text_byte(source, pos, end);
    }
    if pos < end && pos > start {
        fixed_escape(unicode_name(source, start, pos), pos, 1)
    } else {
        Escape::Invalid
    }
}

fn fixed_escape(ok: bool, from: usize, width: usize) -> Escape {
    if ok {
        Escape::Next(from + width)
    } else {
        Escape::Invalid
    }
}

fn wide_escape(source: &[u8], from: usize, end: usize) -> Escape {
    let ok = hex_run(source, from, end, 8) && unicode_range_ok(source, from);
    fixed_escape(ok, from, 8)
}

fn escape_step(source: &[u8], at: usize, end: usize, bytes: bool) -> Escape {
    if end <= at || end - at == 1 {
        return Escape::Next(end);
    }
    let letter = byte_at(source, at + 1);
    let from = at + 2;
    if letter == b'x' {
        return fixed_escape(hex_run(source, from, end, 2), from, 2);
    }
    if bytes {
        return Escape::Next(from);
    }
    if letter == b'u' {
        return fixed_escape(hex_run(source, from, end, 4), from, 4);
    }
    if letter == b'U' {
        return wide_escape(source, from, end);
    }
    if letter == b'N' {
        return named_escape(source, from, end);
    }
    Escape::Next(from)
}

#[expect(
    clippy::assign_op_pattern,
    clippy::needless_bitwise_bool,
    reason = "use the same vectorizable bitwise reduction in both extracted implementations"
)]
fn no_escape(source: &[u8], start: usize, end: usize) -> bool {
    if end > source.len() || start > end || end - start < 32 {
        return false;
    }
    let mut pos = start;
    let mut clean = true;
    while pos < end {
        clean = clean & (source[pos] != b'\\');
        pos += 1;
    }
    clean
}

fn scan_escapes(source: &[u8], start: usize, end: usize, bytes: bool) -> Scan {
    if no_escape(source, start, end) {
        return Scan::Clean;
    }
    let mut pos = start;
    while pos < end {
        if byte_at(source, pos) == b'\\' {
            match escape_step(source, pos, end, bytes) {
                Escape::Next(next) => pos = next,
                Escape::Invalid => return Scan::Bad(pos),
            }
        } else {
            pos = next_text_byte(source, pos, end);
        }
    }
    Scan::Clean
}

fn quote_len(source: &[u8], quote_at: usize, end: usize) -> usize {
    let quote = byte_at(source, quote_at);
    if end >= 6
        && quote_at <= end - 6
        && byte_plus(source, quote_at, 1) == quote
        && byte_plus(source, quote_at, 2) == quote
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
    if prefix.quote_at >= tok.range.end {
        return Ok(());
    }
    let quotes = quote_len(source, prefix.quote_at, tok.range.end);
    let start = prefix.quote_at + quotes;
    let end = if tok.range.end - start >= quotes {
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
    if tok.range.start <= tok.range.end && tok.range.end - tok.range.start <= MAX_INT_DIGITS {
        return Ok(());
    }
    if byte_at(source, tok.range.start) == b'0' {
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

fn kind_at_index(arena: &Tree, index: usize) -> Option<&NodeKind> {
    if index < arena.nodes.len() {
        Some(&arena.nodes[index].kind)
    } else {
        None
    }
}

fn kind_at(arena: &Tree, id: NodeId) -> Option<&NodeKind> {
    kind_at_index(arena, widen(id.0))
}

fn start_at(arena: &Tree, id: NodeId) -> usize {
    let index = widen(id.0);
    if index < arena.nodes.len() {
        arena.nodes[index].range.start
    } else {
        0
    }
}

fn range_at(arena: &Tree, id: NodeId) -> TextRange {
    let index = widen(id.0);
    if index < arena.nodes.len() {
        arena.nodes[index].range
    } else {
        TextRange { start: 0, end: 0 }
    }
}

fn list_item(arena: &Tree, list: NodeList, offset: usize) -> Option<NodeId> {
    if offset >= widen(list.len) {
        return None;
    }
    let at = widen(list.start) + offset;
    if at < arena.lists.len() {
        Some(arena.lists[at])
    } else {
        None
    }
}

fn text_is(source: &[u8], range: TextRange, word: &[u8]) -> bool {
    if range.end < range.start || range.end > source.len() || range.end - range.start != word.len()
    {
        return false;
    }
    let mut offset = 0;
    while offset < word.len() {
        if source[range.start + offset] != word[offset] {
            return false;
        }
        offset += 1;
    }
    true
}

fn is_future_feature(source: &[u8], name: TextRange) -> bool {
    text_is(source, name, b"nested_scopes")
        || text_is(source, name, b"generators")
        || text_is(source, name, b"division")
        || text_is(source, name, b"absolute_import")
        || text_is(source, name, b"with_statement")
        || text_is(source, name, b"print_function")
        || text_is(source, name, b"unicode_literals")
        || text_is(source, name, b"barry_as_FLUFL")
        || text_is(source, name, b"generator_stop")
        || text_is(source, name, b"annotations")
}

fn future_name(source: &[u8], name: TextRange) -> Vec<u8> {
    let mut text = Vec::new();
    let mut pos = name.start;
    while pos < name.end {
        let letter = future_letter(source, pos);
        if letter.1 == 0 || letter.1 > name.end - pos || text.len() >= 16 {
            return Vec::new();
        }
        text.push(letter.0);
        if letter.2 != 0 {
            text.push(letter.2);
        }
        pos += letter.1;
    }
    text
}

fn future_spelling(source: &[u8], name: TextRange, feature: bool) -> bool {
    if feature {
        is_future_feature(source, name)
    } else {
        text_is(source, name, b"__future__")
    }
}

fn future_matches(source: &[u8], name: TextRange, feature: bool) -> bool {
    if all_ascii(source, name.start, name.end) {
        return future_spelling(source, name, feature);
    }
    let text = future_name(source, name);
    let normalized = TextRange {
        start: 0,
        end: text.len(),
    };
    future_spelling(&text, normalized, feature)
}

fn feature_name_ok(source: &[u8], name: TextRange) -> bool {
    future_matches(source, name, true)
}

fn module_body(arena: &Tree) -> Option<NodeList> {
    match kind_at(arena, arena.root) {
        Some(NodeKind::Mod(Mod::Module { body, .. })) => Some(*body),
        Some(NodeKind::Mod(
            Mod::Interactive { .. } | Mod::Expression { .. } | Mod::FunctionType { .. },
        )) => None,
        Some(
            NodeKind::Stmt(..)
            | NodeKind::Expr(..)
            | NodeKind::Comprehension(..)
            | NodeKind::ExceptHandler(..)
            | NodeKind::Arguments(..)
            | NodeKind::Arg(..)
            | NodeKind::Keyword(..)
            | NodeKind::Alias(..)
            | NodeKind::WithItem(..)
            | NodeKind::MatchCase(..)
            | NodeKind::Pattern(..)
            | NodeKind::TypeIgnore(..)
            | NodeKind::TypeParam(..),
        ) => None,
        None => None,
    }
}

fn stmt_view_of(stmt: &Stmt) -> StmtView {
    match stmt {
        Stmt::Expr { value } => StmtView::Expression(*value),
        Stmt::ImportFrom {
            module,
            names,
            level,
        } => StmtView::FromImport {
            module: *module,
            names: *names,
            level: *level,
        },
        Stmt::FunctionDef { .. }
        | Stmt::AsyncFunctionDef { .. }
        | Stmt::ClassDef { .. }
        | Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::Assign { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::AugAssign { .. }
        | Stmt::AnnAssign { .. }
        | Stmt::For { .. }
        | Stmt::AsyncFor { .. }
        | Stmt::While { .. }
        | Stmt::If { .. }
        | Stmt::With { .. }
        | Stmt::AsyncWith { .. }
        | Stmt::Match { .. }
        | Stmt::Raise { .. }
        | Stmt::Try { .. }
        | Stmt::TryStar { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::Global { .. }
        | Stmt::Nonlocal { .. }
        | Stmt::Pass
        | Stmt::Break
        | Stmt::Continue => StmtView::Other,
    }
}

fn stmt_view(arena: &Tree, id: NodeId) -> StmtView {
    match kind_at(arena, id) {
        Some(NodeKind::Stmt(stmt)) => stmt_view_of(stmt),
        Some(
            NodeKind::Mod(..)
            | NodeKind::Expr(..)
            | NodeKind::Comprehension(..)
            | NodeKind::ExceptHandler(..)
            | NodeKind::Arguments(..)
            | NodeKind::Arg(..)
            | NodeKind::Keyword(..)
            | NodeKind::Alias(..)
            | NodeKind::WithItem(..)
            | NodeKind::MatchCase(..)
            | NodeKind::Pattern(..)
            | NodeKind::TypeIgnore(..)
            | NodeKind::TypeParam(..),
        ) => StmtView::Other,
        None => StmtView::Other,
    }
}

fn is_add_or_subtract(op: Operator) -> bool {
    match op {
        Operator::Add | Operator::Sub => true,
        Operator::Mult
        | Operator::MatMult
        | Operator::Div
        | Operator::Mod
        | Operator::Pow
        | Operator::LShift
        | Operator::RShift
        | Operator::BitOr
        | Operator::BitXor
        | Operator::BitAnd
        | Operator::FloorDiv => false,
    }
}

fn is_negation(op: UnaryOperator) -> bool {
    match op {
        UnaryOperator::USub => true,
        UnaryOperator::Invert | UnaryOperator::Not | UnaryOperator::UAdd => false,
    }
}

fn is_string_kind(kind: LiteralKind) -> bool {
    match kind {
        LiteralKind::Str => true,
        LiteralKind::Int
        | LiteralKind::Float
        | LiteralKind::Complex
        | LiteralKind::Bytes
        | LiteralKind::True
        | LiteralKind::False
        | LiteralKind::None
        | LiteralKind::Ellipsis => false,
    }
}

fn is_number_kind(kind: LiteralKind) -> bool {
    match kind {
        LiteralKind::Int | LiteralKind::Float | LiteralKind::Complex => true,
        LiteralKind::Str
        | LiteralKind::Bytes
        | LiteralKind::True
        | LiteralKind::False
        | LiteralKind::None
        | LiteralKind::Ellipsis => false,
    }
}

fn expr_view_of(expr: &Expr, start: usize) -> ExprView {
    match expr {
        Expr::Constant { value, .. } => ExprView::Constant(*value),
        Expr::UnaryOp { op, operand } => {
            if is_negation(*op) {
                ExprView::Negated(*operand)
            } else {
                ExprView::Other
            }
        }
        Expr::BinOp { left, op, right } => {
            if is_add_or_subtract(*op) {
                ExprView::Sum {
                    left: *left,
                    right: *right,
                    start,
                }
            } else {
                ExprView::Other
            }
        }
        Expr::BoolOp { .. }
        | Expr::NamedExpr { .. }
        | Expr::Lambda { .. }
        | Expr::IfExp { .. }
        | Expr::Dict { .. }
        | Expr::Set { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::DictComp { .. }
        | Expr::GeneratorExp { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Compare { .. }
        | Expr::Call { .. }
        | Expr::FormattedValue { .. }
        | Expr::Interpolation { .. }
        | Expr::JoinedStr { .. }
        | Expr::TemplateStr { .. }
        | Expr::Attribute { .. }
        | Expr::Subscript { .. }
        | Expr::Starred { .. }
        | Expr::Name { .. }
        | Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::Slice { .. } => ExprView::Other,
    }
}

fn expr_view(arena: &Tree, id: NodeId) -> ExprView {
    match kind_at(arena, id) {
        Some(NodeKind::Expr(expr)) => expr_view_of(expr, start_at(arena, id)),
        Some(
            NodeKind::Mod(..)
            | NodeKind::Stmt(..)
            | NodeKind::Comprehension(..)
            | NodeKind::ExceptHandler(..)
            | NodeKind::Arguments(..)
            | NodeKind::Arg(..)
            | NodeKind::Keyword(..)
            | NodeKind::Alias(..)
            | NodeKind::WithItem(..)
            | NodeKind::MatchCase(..)
            | NodeKind::Pattern(..)
            | NodeKind::TypeIgnore(..)
            | NodeKind::TypeParam(..),
        ) => ExprView::Other,
        None => ExprView::Other,
    }
}

fn is_docstring(arena: &Tree, id: NodeId) -> bool {
    match stmt_view(arena, id) {
        StmtView::Expression(value) => match expr_view(arena, value) {
            ExprView::Constant(literal) => is_string_kind(literal.kind),
            ExprView::Negated(..) | ExprView::Sum { .. } | ExprView::Other => false,
        },
        StmtView::FromImport { .. } | StmtView::Other => false,
    }
}

fn is_future_module(source: &[u8], module: Option<TextRange>, level: Option<u32>) -> bool {
    match (module, level) {
        (Some(name), Some(0)) => future_matches(source, name, false),
        (Some(..) | None, Some(..) | None) => false,
    }
}

fn alias_name(arena: &Tree, id: NodeId) -> Option<TextRange> {
    match kind_at(arena, id) {
        Some(NodeKind::Alias(alias)) => Some(alias.name),
        Some(
            NodeKind::Mod(..)
            | NodeKind::Stmt(..)
            | NodeKind::Expr(..)
            | NodeKind::Comprehension(..)
            | NodeKind::ExceptHandler(..)
            | NodeKind::Arguments(..)
            | NodeKind::Arg(..)
            | NodeKind::Keyword(..)
            | NodeKind::WithItem(..)
            | NodeKind::MatchCase(..)
            | NodeKind::Pattern(..)
            | NodeKind::TypeIgnore(..)
            | NodeKind::TypeParam(..),
        ) => None,
        None => None,
    }
}

fn check_alias(source: &[u8], arena: &Tree, id: NodeId) -> Result<(), ParseError> {
    match alias_name(arena, id) {
        Some(name) => {
            if feature_name_ok(source, name) {
                Ok(())
            } else {
                Err(refuse(name.start))
            }
        }
        None => Ok(()),
    }
}

fn check_aliases(source: &[u8], arena: &Tree, names: NodeList) -> Result<(), ParseError> {
    let mut offset = 0;
    while offset < widen(names.len) {
        if let Some(id) = list_item(arena, names, offset) {
            check_alias(source, arena, id)?;
        }
        offset += 1;
    }
    Ok(())
}

fn future_import_step(source: &[u8], arena: &Tree, id: NodeId) -> Result<bool, ParseError> {
    match stmt_view(arena, id) {
        StmtView::FromImport {
            module,
            names,
            level,
        } => {
            if !is_future_module(source, module, level) {
                return Ok(false);
            }
            check_aliases(source, arena, names)?;
            Ok(true)
        }
        StmtView::Expression(..) | StmtView::Other => Ok(false),
    }
}

fn future_prefix_start(arena: &Tree, body: NodeList) -> usize {
    match list_item(arena, body, 0) {
        Some(id) if is_docstring(arena, id) => 1,
        Some(..) | None => 0,
    }
}

fn scan_future_imports(
    source: &[u8],
    arena: &Tree,
    body: NodeList,
    from: usize,
) -> Result<(), ParseError> {
    let mut index = from;
    let mut more = true;
    while more {
        match list_item(arena, body, index) {
            Some(id) => {
                more = future_import_step(source, arena, id)?;
                index += 1;
            }
            None => more = false,
        }
    }
    Ok(())
}

fn check_future_imports(source: &[u8], arena: &Tree) -> Result<(), ParseError> {
    match module_body(arena) {
        Some(body) => scan_future_imports(source, arena, body, future_prefix_start(arena, body)),
        None => Ok(()),
    }
}

fn is_imaginary(source: &[u8], range: TextRange) -> bool {
    range.end > range.start
        && range.end <= source.len()
        && (source[range.end - 1] == b'j' || source[range.end - 1] == b'J')
}

fn is_number_with(source: &[u8], arena: &Tree, id: NodeId, imaginary: bool) -> bool {
    match expr_view(arena, id) {
        ExprView::Constant(literal) => {
            is_number_kind(literal.kind) && is_imaginary(source, range_at(arena, id)) == imaginary
        }
        ExprView::Negated(..) | ExprView::Sum { .. } | ExprView::Other => false,
    }
}

fn is_real_part(source: &[u8], arena: &Tree, id: NodeId) -> bool {
    match expr_view(arena, id) {
        ExprView::Negated(operand) => is_number_with(source, arena, operand, false),
        ExprView::Constant(..) => is_number_with(source, arena, id, false),
        ExprView::Sum { .. } | ExprView::Other => false,
    }
}

fn check_complex_value(source: &[u8], arena: &Tree, id: NodeId) -> Result<(), ParseError> {
    match expr_view(arena, id) {
        ExprView::Sum { left, right, start } => {
            if is_real_part(source, arena, left) && is_number_with(source, arena, right, true) {
                Ok(())
            } else {
                Err(refuse(start))
            }
        }
        ExprView::Constant(..) | ExprView::Negated(..) | ExprView::Other => Ok(()),
    }
}

fn check_complex_keys(source: &[u8], arena: &Tree, keys: NodeList) -> Result<(), ParseError> {
    let mut offset = 0;
    while offset < widen(keys.len) {
        if let Some(id) = list_item(arena, keys, offset) {
            check_complex_value(source, arena, id)?;
        }
        offset += 1;
    }
    Ok(())
}

fn mark(marks: &mut [bool], id: NodeId) {
    let index = widen(id.0);
    if index < marks.len() {
        marks[index] = true;
    }
}

fn mark_optional(marks: &mut [bool], id: Option<NodeId>) {
    if let Some(node) = id {
        mark(marks, node);
    }
}

fn mark_list(arena: &Tree, marks: &mut [bool], list: NodeList) {
    let mut offset = 0;
    while offset < widen(list.len) {
        if let Some(id) = list_item(arena, list, offset) {
            mark(marks, id);
        }
        offset += 1;
    }
}

fn mark_module(arena: &Tree, marks: &mut [bool], module: &Mod) {
    match module {
        Mod::Module { body, .. } | Mod::Interactive { body } => mark_list(arena, marks, *body),
        Mod::Expression { .. } | Mod::FunctionType { .. } => {}
    }
}

fn mark_branches(arena: &Tree, marks: &mut [bool], body: NodeList, orelse: NodeList) {
    mark_list(arena, marks, body);
    mark_list(arena, marks, orelse);
}

fn mark_statement(arena: &Tree, marks: &mut [bool], stmt: &Stmt) {
    match stmt {
        Stmt::FunctionDef { body, .. }
        | Stmt::AsyncFunctionDef { body, .. }
        | Stmt::ClassDef { body, .. }
        | Stmt::With { body, .. }
        | Stmt::AsyncWith { body, .. } => mark_list(arena, marks, *body),
        Stmt::For { body, orelse, .. }
        | Stmt::AsyncFor { body, orelse, .. }
        | Stmt::While { body, orelse, .. }
        | Stmt::If { body, orelse, .. } => mark_branches(arena, marks, *body, *orelse),
        Stmt::Match { cases, .. } => mark_list(arena, marks, *cases),
        Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        }
        | Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        } => {
            mark_list(arena, marks, *body);
            mark_list(arena, marks, *handlers);
            mark_list(arena, marks, *orelse);
            mark_list(arena, marks, *finalbody);
        }
        Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::Assign { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::AugAssign { .. }
        | Stmt::AnnAssign { .. }
        | Stmt::Raise { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::ImportFrom { .. }
        | Stmt::Global { .. }
        | Stmt::Nonlocal { .. }
        | Stmt::Expr { .. }
        | Stmt::Pass
        | Stmt::Break
        | Stmt::Continue => {}
    }
}

fn mark_case(arena: &Tree, marks: &mut [bool], case: &MatchCase) {
    mark(marks, case.pattern);
    mark_list(arena, marks, case.body);
}

fn mark_handler(arena: &Tree, marks: &mut [bool], handler: &ExceptHandler) {
    match handler {
        ExceptHandler::ExceptHandler { body, .. } => mark_list(arena, marks, *body),
    }
}

fn visit_pattern(
    source: &[u8],
    arena: &Tree,
    marks: &mut [bool],
    pattern: &Pattern,
) -> Result<(), ParseError> {
    match pattern {
        Pattern::MatchValue { value } => check_complex_value(source, arena, *value),
        Pattern::MatchMapping { keys, patterns, .. } => {
            mark_list(arena, marks, *patterns);
            check_complex_keys(source, arena, *keys)
        }
        Pattern::MatchClass {
            patterns,
            kwd_patterns,
            ..
        } => {
            mark_list(arena, marks, *patterns);
            mark_list(arena, marks, *kwd_patterns);
            Ok(())
        }
        Pattern::MatchSequence { patterns } | Pattern::MatchOr { patterns } => {
            mark_list(arena, marks, *patterns);
            Ok(())
        }
        Pattern::MatchAs { pattern, .. } => {
            mark_optional(marks, *pattern);
            Ok(())
        }
        Pattern::MatchSingleton { .. } | Pattern::MatchStar { .. } => Ok(()),
    }
}

fn visit_kind(
    source: &[u8],
    arena: &Tree,
    marks: &mut [bool],
    kind: &NodeKind,
) -> Result<(), ParseError> {
    match kind {
        NodeKind::Mod(module) => mark_module(arena, marks, module),
        NodeKind::Stmt(stmt) => mark_statement(arena, marks, stmt),
        NodeKind::MatchCase(case) => mark_case(arena, marks, case),
        NodeKind::ExceptHandler(handler) => mark_handler(arena, marks, handler),
        NodeKind::Pattern(pattern) => return visit_pattern(source, arena, marks, pattern),
        NodeKind::Expr(..)
        | NodeKind::Comprehension(..)
        | NodeKind::Arguments(..)
        | NodeKind::Arg(..)
        | NodeKind::Keyword(..)
        | NodeKind::Alias(..)
        | NodeKind::WithItem(..)
        | NodeKind::TypeIgnore(..)
        | NodeKind::TypeParam(..) => {}
    }
    Ok(())
}

fn visit_marked(
    source: &[u8],
    arena: &Tree,
    marks: &mut [bool],
    index: usize,
) -> Result<(), ParseError> {
    match kind_at_index(arena, index) {
        Some(kind) => visit_kind(source, arena, marks, kind),
        None => Ok(()),
    }
}

fn fresh_marks(count: usize) -> Vec<bool> {
    let mut marks = Vec::new();
    let mut index = 0;
    while index < count {
        marks.push(false);
        index += 1;
    }
    marks
}

fn count_marked(marks: &[bool]) -> usize {
    let mut count = 0;
    let mut index = 0;
    while index < marks.len() {
        if marks[index] {
            count += 1;
        }
        index += 1;
    }
    count
}

fn scan_marked(source: &[u8], arena: &Tree, marks: &mut [bool]) -> Result<(), ParseError> {
    let mut index = marks.len();
    while index > 0 {
        index -= 1;
        if marks[index] {
            visit_marked(source, arena, marks, index)?;
        }
    }
    Ok(())
}

fn grow_marks(source: &[u8], arena: &Tree, marks: &mut [bool]) -> Result<(), ParseError> {
    let mut before = count_marked(marks);
    let mut changed = true;
    while changed {
        scan_marked(source, arena, marks)?;
        let after = count_marked(marks);
        changed = after != before;
        before = after;
    }
    Ok(())
}

fn has_pattern(arena: &Tree) -> bool {
    let mut index = 0;
    while index < arena.nodes.len() {
        if let Some(NodeKind::Pattern(..)) = kind_at_index(arena, index) {
            return true;
        }
        index += 1;
    }
    false
}

fn check_complex_parts(source: &[u8], arena: &Tree) -> Result<(), ParseError> {
    if !has_pattern(arena) {
        return Ok(());
    }
    let mut marks = fresh_marks(arena.nodes.len());
    let root = widen(arena.root.0);
    if root >= marks.len() {
        return Ok(());
    }
    marks[root] = true;
    grow_marks(source, arena, &mut marks)
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::{all_ascii, check, parse_checked, parse_checked_packed};
    use crate::error::ParseError;
    use crate::lexer::{tokenize, tokenize_packed};
    use crate::packed::PackedTokens;
    use crate::parser::parse;
    use crate::text::TextRange;
    use crate::token::{Token, TokenKind};
    use crate::tree::{
        Expr, Literal, LiteralKind, MatchCase, Mod, Node, NodeId, NodeKind, NodeList, Operator,
        Pattern, Stmt, Tree,
    };

    fn refused(source: &str) -> bool {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return false;
        };
        let tree = parse(source.as_bytes(), &tokens).unwrap_or_else(|_| bare_tree());
        check(source.as_bytes(), &tokens, &tree).is_err()
    }

    fn accepted(source: &str) -> bool {
        let bytes = source.as_bytes();
        let Ok(tokens) = tokenize(bytes) else {
            return false;
        };
        let Ok(packed) = tokenize_packed(bytes) else {
            panic!("packed lexer rejected {source}");
        };
        let plain = parse_checked(bytes, &tokens).is_ok();
        assert_eq!(parse_checked_packed(bytes, packed).is_ok(), plain);
        plain
    }

    fn rejection(parsed: &Result<Tree, ParseError>) -> (&'static str, usize) {
        match parsed {
            Err(ParseError::InvalidSyntax { offset }) => ("syntax", *offset),
            Err(ParseError::TooDeep { offset }) => ("depth", *offset),
            Err(ParseError::TooLarge) | Ok(_) => panic!("expected an error with an offset"),
        }
    }

    #[test]
    fn packed_errors_keep_parse_and_check_priority() {
        let mut deep = String::from("'a' b'b'\n");
        deep.push_str(&"not ".repeat(5000));
        deep.push_str("x\n");
        for source in [
            "f'{x!z}'\n'a' b'b'\n",
            "'\\x'\nf'{x!z}'\n",
            "\u{feff}# heading\nx = (\n f'{x:{y:{z=}}}'\n)\n",
            "from __future__ import nope\nmatch x:\n    case 1 + 2: pass\n",
            "'a' b'b'\n# ignored\nx +\n",
            &deep,
        ] {
            let bytes = source.as_bytes();
            let Ok(tokens) = tokenize(bytes) else {
                panic!("lex error");
            };
            let Ok(packed) = tokenize_packed(bytes) else {
                panic!("packed lex error");
            };
            let plain = rejection(&parse_checked(bytes, &tokens));
            let compact = rejection(&parse_checked_packed(bytes, packed));
            assert_eq!(plain.0, if source == deep { "depth" } else { "syntax" });
            assert_eq!(compact, plain);
        }
    }

    #[test]
    fn packed_syntax_error_keeps_a_wide_offset_and_requires_eof() {
        let tokens = [
            token(TokenKind::Comment, 0, 7),
            token(TokenKind::Plus, TOP, 1),
            token(TokenKind::EndOfFile, TOP, TOP),
            token(TokenKind::NonLogicalNewline, TOP, 0),
        ];
        for (stream, expected) in [(tokens.as_slice(), TOP), (&tokens[..2], 0)] {
            let packed = PackedTokens::from_tokens(stream);
            assert!(matches!(
                parse_checked_packed(b"", packed),
                Err(ParseError::InvalidSyntax { offset }) if offset == expected
            ));
        }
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

    fn refused_at(source: &str, expected: usize) -> bool {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            return false;
        };
        matches!(
            check(source.as_bytes(), &tokens, &bare_tree()),
            Err(crate::ParseError::InvalidSyntax { offset }) if offset == expected
        )
    }

    #[test]
    fn token_errors_follow_check_priority() {
        assert!(refused_at("f'{x!z}'\n'a' b'b'\n", 13));
        assert!(refused_at("'\\x'\nf'{x!z}'\n", 10));
        let mut text = digits(4301, '1');
        let offset = text.len() + 2;
        text.push_str("\n'\\x'\n");
        assert!(refused_at(&text, offset));
    }

    #[test]
    fn stream_checks_numbers_after_debug_fields_and_conversions() {
        assert!(refused_at("f'{x!1}'\n", 5));
        let mut valid = String::from("f'{x=}'\n");
        valid.push_str(&digits(4300, '1'));
        assert!(accepted(&valid));
        let mut invalid = String::from("f'{x:{y:{z=}}}'\n");
        let offset = invalid.len() + 4;
        invalid.push_str(&digits(4301, '1'));
        assert!(refused_at(&invalid, offset));
    }

    #[test]
    fn alias_checks_decode_across_scan_windows() {
        let mut offset = 253;
        while offset < 258 {
            let mut alias = digits(offset - 4, ' ');
            alias.push_str("Ｎone\n");
            assert!(!super::no_alias(alias.as_bytes()));
            assert!(refused_at(&alias, offset));
            let mut ordinary = digits(offset - 4, ' ');
            ordinary.push_str("π\n");
            assert!(super::no_alias(ordinary.as_bytes()));
            assert!(accepted(&ordinary));
            offset += 1;
        }
        assert!(super::no_alias("café = True\n".as_bytes()));
        assert!(!super::no_alias("Nonｅ".as_bytes()));
        assert!(refused_at("π = f'{x:{y:{z=}}}'\n", 16));
    }

    #[test]
    fn field_retry_survives_the_end_of_a_string() {
        assert!(!super::retry_fields(false, TokenKind::Equal, 0));
        assert!(!super::retry_fields(false, TokenKind::Name, 1));
        let hit = super::retry_fields(false, TokenKind::Equal, 2);
        assert!(hit);
        assert!(super::retry_fields(hit, TokenKind::Name, 1));
        assert!(super::retry_fields(hit, TokenKind::Name, 0));
        assert!(refused_at("t'{x:{y:{z=}}}'\na = 0\n", 11));
    }

    #[test]
    fn field_retries_preserve_errors_and_offsets() {
        assert!(accepted("x = 0\ns = f'{x=}'\n"));
        assert!(accepted("x = t'{call(key=3)}'\n"));
        assert!(refused_at("f'{x:{y:{z=}}}'\n", 11));
        assert!(refused_at("f'{x:{y:{z=}}}'\n'a' b'b'\n", 20));
        assert!(refused_at("Ｎone = 1\nf'{x!z}'\n", 16));
        assert!(refused_at("s = f'{x=}'\nＴrue\n", 12));
    }

    #[test]
    fn missing_conversion_points_to_end_of_source() {
        let bang = token(TokenKind::Exclamation, 0, 1);
        assert!(matches!(
            check(b"!", &[bang], &bare_tree()),
            Err(crate::ParseError::InvalidSyntax { offset: 1 })
        ));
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
        assert!(accepted("t'{x!\u{1d482}:>3}'\n"));
        assert!(accepted("f'{x=!\u{17f}}'\n"));
        assert!(refused("f'{x!\u{e9}}'\n"));
        assert!(refused("t'{x!\u{ff52}s}'\n"));
        assert!(refused("f'{x!s\u{301}}'\n"));
    }

    #[test]
    fn escape_scan_checks_the_whole_span() {
        let text = b"\\0123456789abcdef0123456789abcdef\\";
        assert!(!super::no_escape(text, 1, 32));
        assert!(super::no_escape(text, 1, 33));
        assert!(!super::no_escape(text, 0, 33));
        assert!(!super::no_escape(text, 1, 34));
        assert!(!super::no_escape(text, 1, 35));
        assert!(!super::no_escape(text, 33, 1));
        assert!(accepted("f'{x}0123456789abcdef0123456789abcdefé'\n"));
        assert!(accepted("'0123456789abcdef0123456789abcdef\\\\x'\n"));
        assert!(refused_at(
            "'\\x410123456789abcdef0123456789abcdef\\x'\n",
            37
        ));
        assert!(refused_at(
            "t'0123456789abcdef0123456789abcdef\\u12{x}'\n",
            34
        ));
    }

    #[test]
    fn unicode_names_must_identify_one_character() {
        assert!(refused_at("s = \"\\N{NOT A REAL CHARACTER}\"\n", 5));
        assert!(refused("'\\N{KEYCAP DIGIT ONE}'\n"));
        assert!(refused("'\\N{CJK UNIFIED IDEOGRAPH-04E00}'\n"));
        assert!(refused("'\\N{LATIN  SMALL LETTER A}'\n"));
        assert!(refused("'\\N{TANGUT IDEOGRAPH-18D09}'\n"));
        assert!(refused("'\\N{é}'\n"));
        assert!(refused("f'\\N{DIGIT ON}{x}'\n"));
        assert!(refused("t'{x:\\N{DIGIT ONE }}'\n"));
        assert!(accepted("'\\N{NUL}\\N{lf}\\N{Zwj}'\n"));
        assert!(accepted(
            "'\\N{LATIN small LETTER a}\\N{HANGUL SYLLABLE ga}'\n"
        ));
        assert!(accepted(
            "'\\N{cjk unified ideograph-4e00}\\N{TANGUT IDEOGRAPH-18D08}'\n"
        ));
        assert!(accepted("r'\\N{foo}'\n"));
        assert!(accepted("b'\\N{foo}'\n"));
        assert!(accepted("'\\\\N{foo}'\n"));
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
        assert!(refused("'\\N{foo}'\n"));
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
    fn decimal_limit_counts_digits_even_when_the_token_is_longer() {
        let mut text = digits(4299, '1');
        text.push_str("_2");
        assert!(accepted(&text));
        text.push('3');
        assert!(refused(&text));

        let reversed = Token {
            kind: TokenKind::Number,
            range: TextRange { start: 1, end: 0 },
        };
        assert!(super::int_digits_step(b"1", reversed).is_ok());
    }

    #[test]
    fn decimal_limit_excludes_leading_zero_floats_before_else() {
        let mut text = String::from("x if ");
        let mut integer = String::from("x if ");
        let mut count = 0;
        while count < 4300 {
            text.push('0');
            integer.push('1');
            count += 1;
        }
        text.push_str("1else y");
        integer.push_str("1else y");
        assert!(accepted(&text));
        assert!(refused_at(&integer, 5));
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
    fn unknown_future_features_are_refused_in_the_prefix() {
        assert!(refused("from __future__ import nope\n"));
        assert!(refused("from __future__ import braces\n"));
        assert!(refused("from __future__ import *\n"));
        assert!(refused("from __future__ import annotations, nope\n"));
        assert!(refused("from __future__ import (annotations,\n nope)\n"));
        assert!(refused("from __future__ import nope as annotations\n"));
        assert!(refused("'doc'\nfrom __future__ import nope\n"));
        assert!(refused("'a' 'b'\nfrom __future__ import nope\n"));
        assert!(refused("'a'; from __future__ import nope\n"));
        assert!(refused("# c\n'a'\nfrom __future__ import nope\n"));
        assert!(refused(
            "from __future__ import annotations\nfrom __future__ import nope\n"
        ));
        assert!(!refused("from __future__ import annotations as nope\n"));
        assert!(!refused(
            "from __future__ import generator_stop, barry_as_FLUFL\n"
        ));
        assert!(!refused("from .__future__ import braces\n"));
        assert!(!refused("from __future__.x import braces\n"));
        assert!(refused("from __future__ import \u{ff4e}ope\n"));
    }

    #[test]
    fn future_imports_compare_normalized_module_and_feature_names() {
        assert!(refused("from __future__ import é\n"));
        assert!(refused("from __ｆuture__ import nope\n"));
        assert!(refused("from _＿future__ import annotations, ｂraces\n"));
        assert!(refused("from __future__ import annótations\n"));
        assert!(refused("from __future__ import unicode_literaⅼsX\n"));
        assert!(!refused("from __ｆuture__ import ａnnotations as é\n"));
        assert!(!refused("from __future__ import dⅳision, diⅵsion\n"));
        assert!(!refused(
            "from __future__ import neﬅed_scopes, generator_ﬆop\n"
        ));
        assert!(!refused("from _＿future__ import unicode_literaⅼs\n"));
        assert!(!refused("from .__ｆuture__ import é\n"));
        assert!(!refused("x = 0\nfrom __ｆuture__ import é\n"));
    }

    #[test]
    fn the_future_prefix_ends_at_the_first_other_statement() {
        assert!(!refused("x = 1\nfrom __future__ import nope\n"));
        assert!(!refused("import os\nfrom __future__ import nope\n"));
        assert!(!refused("'a'\n'b'\nfrom __future__ import nope\n"));
        assert!(!refused("b'a'\nfrom __future__ import nope\n"));
        assert!(!refused("f'a'\nfrom __future__ import nope\n"));
        assert!(!refused("1\nfrom __future__ import nope\n"));
        assert!(!refused("'a'; x = 1\nfrom __future__ import nope\n"));
        assert!(!refused(
            "from os import path\nfrom __future__ import nope\n"
        ));
        assert!(!refused("if 1:\n    from __future__ import nope\n"));
        assert!(!refused(
            "from __future__ import annotations\n'b'\nfrom __future__ import nope\n"
        ));
    }

    #[test]
    fn checked_parse_tracks_patterns_without_trusting_caller_trees() {
        for (text, patterns, valid) in [
            ("match = case + 1", false, true),
            ("match x:\n    case [a, b]: pass", true, true),
            ("match x:\n    case 1 + 2j: pass", true, true),
            ("match x:\n    case 1 + 2: pass", true, false),
            ("match x:\n    case {1j + 1j: v}: pass", true, false),
        ] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else {
                panic!("lex error");
            };
            let Ok((tree, scan)) = super::parse_tracked(source, &tokens) else {
                panic!("parse error for {text}");
            };
            assert_eq!(scan, patterns, "{text}");
            assert_eq!(super::has_pattern(&tree), scan, "{text}");
            assert_eq!(check(source, &tokens, &tree).is_ok(), valid, "{text}");
            assert_eq!(accepted(text), valid, "{text}");
        }
    }

    #[test]
    fn complex_literal_patterns_need_a_real_and_an_imaginary_part() {
        assert!(refused("match x:\n    case 1 + 2:\n        pass\n"));
        assert!(refused("match x:\n    case -1 - 2:\n        pass\n"));
        assert!(refused("match x:\n    case 1j + 2j:\n        pass\n"));
        assert!(refused("match x:\n    case 1j + 1:\n        pass\n"));
        assert!(refused("match x:\n    case [1 + 2]:\n        pass\n"));
        assert!(refused("match x:\n    case C(a=1 + 2):\n        pass\n"));
        assert!(refused("match x:\n    case 1 + 2 | 3:\n        pass\n"));
        assert!(refused("match x:\n    case {1 + 2: y}:\n        pass\n"));
        assert!(refused("match x:\n    case {1j + 1j: y}:\n        pass\n"));
        assert!(refused(
            "def f():\n    match x:\n        case 1 + 2:\n            pass\n"
        ));
        assert!(refused(
            "match x:\n    case 1:\n        match y:\n            case 1 + 2:\n                pass\n"
        ));
        assert!(!refused("match x:\n    case 1 + 2j:\n        pass\n"));
        assert!(!refused(
            "match x:\n    case -1.5e3 - 2_0J:\n        pass\n"
        ));
        assert!(!refused(
            "match x:\n    case {1 + 2j: y, 3: z}:\n        pass\n"
        ));
        assert!(!refused(
            "match x:\n    case -1j | 1j | 1 | 2:\n        pass\n"
        ));
        assert!(!refused("x = 1 + 2\n"));
    }

    fn pushed(tree: &mut Tree, kind: NodeKind, start: usize, end: usize) -> NodeId {
        let range = TextRange { start, end };
        let Ok(id) = tree.push(Node { kind, range }) else {
            return NodeId(0);
        };
        id
    }

    fn bare_tree() -> Tree {
        Tree {
            nodes: Vec::new(),
            lists: Vec::new(),
            identifiers: Vec::new(),
            optional_lists: Vec::new(),
            cmp_operators: Vec::new(),
            root: NodeId(0),
        }
    }

    fn number(tree: &mut Tree, start: usize, end: usize) -> NodeId {
        let literal = Literal {
            range: TextRange { start, end },
            kind: LiteralKind::Int,
        };
        let kind = NodeKind::Expr(Expr::Constant {
            value: literal,
            kind: None,
        });
        pushed(tree, kind, start, end)
    }

    fn bad_sum_pattern(tree: &mut Tree) -> NodeId {
        let left = number(tree, 0, 1);
        let right = number(tree, 4, 5);
        let sum = Expr::BinOp {
            left,
            op: Operator::Add,
            right,
        };
        let value = pushed(tree, NodeKind::Expr(sum), 0, 5);
        pushed(tree, NodeKind::Pattern(Pattern::MatchValue { value }), 0, 5)
    }

    fn module_over(tree: &mut Tree, body: &[NodeId]) {
        let list = tree.push_list(body).ok();
        let Some(body) = list else {
            return;
        };
        let type_ignores = NodeList { start: 0, len: 0 };
        let module = NodeKind::Mod(Mod::Module { body, type_ignores });
        tree.root = pushed(tree, module, 0, 5);
    }

    #[test]
    fn unreachable_patterns_are_never_checked() {
        let mut tree = bare_tree();
        bad_sum_pattern(&mut tree);
        module_over(&mut tree, &[]);
        assert!(check(b"1 + 2", &[], &tree).is_ok());
    }

    #[test]
    fn reachable_patterns_are_checked_through_cases_and_statements() {
        let mut tree = bare_tree();
        let pattern = bad_sum_pattern(&mut tree);
        let empty = NodeList { start: 0, len: 0 };
        let body = tree.push_list(&[]).unwrap_or(empty);
        let case = MatchCase {
            pattern,
            guard: None,
            body,
        };
        let case = pushed(&mut tree, NodeKind::MatchCase(case), 0, 5);
        let cases = tree.push_list(&[case]).unwrap_or(empty);
        let subject = number(&mut tree, 0, 1);
        let stmt = Stmt::Match { subject, cases };
        let stmt = pushed(&mut tree, NodeKind::Stmt(stmt), 0, 5);
        module_over(&mut tree, &[stmt]);
        assert!(check(b"1 + 2", &[], &tree).is_err());
    }

    #[test]
    fn parents_pushed_before_their_children_are_still_reached() {
        let mut tree = bare_tree();
        let empty = NodeList { start: 0, len: 0 };
        let body = tree.push_list(&[NodeId(1)]).unwrap_or(empty);
        let cases = tree.push_list(&[NodeId(2)]).unwrap_or(empty);
        let no_body = tree.push_list(&[]).unwrap_or(empty);
        let module = NodeKind::Mod(Mod::Module {
            body,
            type_ignores: empty,
        });
        pushed(&mut tree, module, 0, 5);
        let stmt = Stmt::Match {
            subject: NodeId(4),
            cases,
        };
        pushed(&mut tree, NodeKind::Stmt(stmt), 0, 5);
        let case = MatchCase {
            pattern: NodeId(3),
            guard: None,
            body: no_body,
        };
        pushed(&mut tree, NodeKind::MatchCase(case), 0, 5);
        let pattern = Pattern::MatchValue { value: NodeId(6) };
        pushed(&mut tree, NodeKind::Pattern(pattern), 0, 5);
        number(&mut tree, 0, 1);
        number(&mut tree, 4, 5);
        let sum = Expr::BinOp {
            left: NodeId(4),
            op: Operator::Add,
            right: NodeId(5),
        };
        pushed(&mut tree, NodeKind::Expr(sum), 0, 5);
        tree.root = NodeId(0);
        assert!(check(b"1 + 2", &[], &tree).is_err());
    }

    #[test]
    fn an_empty_or_out_of_range_tree_is_not_refused() {
        let tree = bare_tree();
        assert!(check(b"", &[], &tree).is_ok());
        let mut tree = bare_tree();
        tree.root = NodeId(7);
        assert!(check(b"", &[], &tree).is_ok());
    }

    const TOP: usize = usize::MAX;

    const KINDS: [TokenKind; 12] = [
        TokenKind::String,
        TokenKind::FstringStart,
        TokenKind::FstringMiddle,
        TokenKind::FstringEnd,
        TokenKind::TstringStart,
        TokenKind::TstringMiddle,
        TokenKind::TstringEnd,
        TokenKind::Exclamation,
        TokenKind::Name,
        TokenKind::Number,
        TokenKind::Newline,
        TokenKind::EndOfFile,
    ];

    const RANGES: [(usize, usize); 14] = [
        (TOP, TOP),
        (TOP, 0),
        (0, 0),
        (5, 2),
        (TOP - 1, TOP),
        (TOP - 3, TOP),
        (TOP - 11, TOP),
        (TOP - 20, TOP),
        (TOP, TOP - 1),
        (TOP - 5, TOP - 2),
        (TOP - 7, TOP - 7),
        (TOP - 12, TOP - 1),
        (1, 3),
        (0, 7),
    ];

    fn token(kind: TokenKind, start: usize, end: usize) -> Token {
        Token {
            kind,
            range: TextRange { start, end },
        }
    }

    fn all_tokens() -> Vec<Token> {
        let mut tokens = Vec::new();
        let mut kind = 0;
        while kind < KINDS.len() {
            let mut range = 0;
            while range < RANGES.len() {
                tokens.push(token(KINDS[kind], RANGES[range].0, RANGES[range].1));
                range += 1;
            }
            kind += 1;
        }
        tokens
    }

    #[test]
    fn ascii_check_treats_missing_bytes_as_zero() {
        let source = b"ab\x80c";
        assert!(all_ascii(source, 0, 2));
        assert!(!all_ascii(source, 0, usize::MAX));
        assert!(all_ascii(source, 3, usize::MAX));
        assert!(all_ascii(source, 2, 1));
        assert!(all_ascii(source, usize::MAX, usize::MAX));
    }

    #[test]
    fn string_checks_skip_the_zero_padding_past_eof() {
        let tree = bare_tree();
        let string = token(TokenKind::String, 0, TOP);
        assert!(check(b"", &[string], &tree).is_ok());
        assert!(check(b"'ok'", &[string], &tree).is_ok());
        let middle = token(TokenKind::FstringMiddle, 0, TOP);
        assert!(check(b"\\", &[middle], &tree).is_ok());
        assert!(check(b"\\N{LF}", &[middle], &tree).is_ok());
        assert!(matches!(
            check(b"\\N{a}", &[middle], &tree),
            Err(crate::ParseError::InvalidSyntax { offset: 0 })
        ));
        assert!(matches!(
            check(b"x\\N{a", &[middle], &tree),
            Err(crate::ParseError::InvalidSyntax { offset: 1 })
        ));
        let tokens = [
            string,
            token(TokenKind::Newline, 4, 5),
            token(TokenKind::EndOfFile, 5, 5),
        ];
        assert!(parse_checked(b"'ok'\n", &tokens).is_ok());
        assert!(parse_checked(b"'\\x'\n", &tokens).is_err());
    }

    #[test]
    fn extreme_token_ranges_never_overflow() {
        let sources: [&[u8]; 3] = [b"", b"\\x\\U00110000\\N{a}", b"0123456789_"];
        let all = all_tokens();
        let tree = bare_tree();
        let mut which = 0;
        while which < sources.len() {
            let mut index = 0;
            while index < all.len() {
                let pair = [all[index], token(TokenKind::Name, TOP, TOP)];
                let _ = check(sources[which], &pair, &tree);
                let _ = check(sources[which], &all[index..=index], &tree);
                index += 1;
            }
            let _ = check(sources[which], &all, &tree);
            which += 1;
        }
    }

    #[test]
    fn extreme_ranges_have_the_unbounded_meaning() {
        let tree = bare_tree();
        let bang = token(TokenKind::Exclamation, TOP - 1, TOP);
        let name = token(TokenKind::Name, TOP, TOP);
        assert!(check(b"", &[bang, name], &tree).is_err());
        let lone = token(TokenKind::Name, TOP - 1, TOP);
        assert!(check(b"", &[bang, lone], &tree).is_err());
        let ok = token(TokenKind::Name, TOP, TOP);
        let bang_at_top = token(TokenKind::Exclamation, TOP - 1, TOP);
        assert!(check(b"", &[bang_at_top, ok], &tree).is_err());
        let string = token(TokenKind::String, TOP - 3, TOP);
        assert!(check(b"", &[string], &tree).is_ok());
        let middle = token(TokenKind::FstringMiddle, TOP - 3, TOP);
        assert!(check(b"", &[middle], &tree).is_ok());
        let backwards = token(TokenKind::String, 9, 2);
        assert!(check(b"'\\x'", &[backwards], &tree).is_ok());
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
