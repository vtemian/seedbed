use crate::error::LexError;
use crate::lexer::cursor::{byte_at, is_line_end};
use crate::lexer::string::{Literal, character_end};
use crate::lexer::{Lexer, close, emit, open, with_equal};
use crate::token::TokenKind;

const MAX_NESTED_STRINGS: usize = 149;
const MAX_NESTED_FIELDS: usize = 3;

#[derive(Clone, Copy)]
pub(crate) enum Interpolation {
    Format,
    Template,
}

#[derive(Clone, Copy)]
pub(crate) enum Part {
    Text,
    Field,
    Spec,
    ResumedSpec,
}

#[derive(Clone, Copy)]
pub(crate) struct Context {
    interpolation: Interpolation,
    quote: u8,
    triple: bool,
    raw: bool,
    opening: usize,
    depth: usize,
    fields: usize,
    part: Part,
}

fn start_kind(interpolation: Interpolation) -> TokenKind {
    match interpolation {
        Interpolation::Format => TokenKind::FstringStart,
        Interpolation::Template => TokenKind::TstringStart,
    }
}

fn middle_kind(interpolation: Interpolation) -> TokenKind {
    match interpolation {
        Interpolation::Format => TokenKind::FstringMiddle,
        Interpolation::Template => TokenKind::TstringMiddle,
    }
}

fn end_kind(interpolation: Interpolation) -> TokenKind {
    match interpolation {
        Interpolation::Format => TokenKind::FstringEnd,
        Interpolation::Template => TokenKind::TstringEnd,
    }
}

fn is_text(context: Context) -> bool {
    match context.part {
        Part::Text => true,
        Part::Field | Part::Spec | Part::ResumedSpec => false,
    }
}

fn is_spec(context: Context) -> bool {
    match context.part {
        Part::Spec | Part::ResumedSpec => true,
        Part::Text | Part::Field => false,
    }
}

fn is_field(context: Context) -> bool {
    match context.part {
        Part::Field => true,
        Part::Text | Part::Spec | Part::ResumedSpec => false,
    }
}

fn doubles_braces(context: Context) -> bool {
    match context.part {
        Part::Text | Part::ResumedSpec => true,
        Part::Field | Part::Spec => false,
    }
}

fn with_part(context: Context, depth: usize, fields: usize, part: Part) -> Context {
    let mut next = context;
    next.depth = depth;
    next.fields = fields;
    next.part = part;
    next
}

fn unterminated(context: Context) -> LexError {
    LexError::UnexpectedByte {
        offset: context.opening,
    }
}

pub(crate) fn top<const COMPACT: bool>(state: &Lexer<COMPACT>) -> Option<Context> {
    let level = state.context_levels;
    if level == 0 || level > state.contexts.len() {
        return None;
    }
    Some(state.contexts[level - 1])
}

fn replace_top<const COMPACT: bool>(state: &mut Lexer<COMPACT>, context: Context) {
    let level = state.context_levels;
    if level > 0 && level <= state.contexts.len() {
        state.contexts[level - 1] = context;
    }
}

fn save_context<const COMPACT: bool>(state: &mut Lexer<COMPACT>, context: Context) {
    if state.context_levels < state.contexts.len() {
        state.contexts[state.context_levels] = context;
    } else {
        state.contexts.push(context);
    }
    state.context_levels += 1;
}

fn drop_context<const COMPACT: bool>(state: &mut Lexer<COMPACT>) {
    if state.context_levels > 0 {
        state.context_levels -= 1;
    }
}

pub(crate) fn text_context<const COMPACT: bool>(state: &Lexer<COMPACT>) -> Option<Context> {
    match top(state) {
        Some(context) => outside_field(context),
        None => None,
    }
}

fn outside_field(context: Context) -> Option<Context> {
    if is_field(context) {
        None
    } else {
        Some(context)
    }
}

fn field_context<const COMPACT: bool>(state: &Lexer<COMPACT>) -> Option<Context> {
    match top(state) {
        Some(context) => at_field_level(context, state.depth),
        None => None,
    }
}

fn at_field_level(context: Context, depth: usize) -> Option<Context> {
    if is_field(context) && context.depth == depth {
        Some(context)
    } else {
        None
    }
}

pub(crate) fn strings_closed<const COMPACT: bool>(state: &Lexer<COMPACT>) -> Result<(), LexError> {
    match top(state) {
        Some(context) => Err(unterminated(context)),
        None => Ok(()),
    }
}

pub(crate) fn lex_string_start<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
    quote_at: usize,
    interpolation: Interpolation,
    raw: bool,
) -> Result<(), LexError> {
    if state.context_levels >= MAX_NESTED_STRINGS {
        return Err(LexError::TooManyNestedStrings { offset: state.pos });
    }
    let quote = source[quote_at];
    let triple = byte_at(source, quote_at + 1) == quote && byte_at(source, quote_at + 2) == quote;
    let end = if triple { quote_at + 3 } else { quote_at + 1 };
    let context = Context {
        interpolation,
        quote,
        triple,
        raw,
        opening: quote_at,
        depth: state.depth,
        fields: 0,
        part: Part::Text,
    };
    save_context(state, context);
    emit(state, start_kind(interpolation), end);
    Ok(())
}

pub(crate) fn lex_text<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
    context: Context,
) -> Result<(), LexError> {
    let pos = state.pos;
    if closes(source, pos, context) {
        return lex_string_end(state, context);
    }
    if opens_field(source, pos, context) {
        return open_field(state, context);
    }
    if closes_spec(source, pos, context) {
        return close_field(state, context);
    }
    let end = scan_text(source, pos, context)?;
    if end <= pos {
        return Err(LexError::UnexpectedByte { offset: pos });
    }
    emit(state, middle_kind(context.interpolation), end);
    Ok(())
}

fn closes(source: &[u8], pos: usize, context: Context) -> bool {
    let quote = context.quote;
    byte_at(source, pos) == quote
        && (!context.triple
            || (byte_at(source, pos + 1) == quote && byte_at(source, pos + 2) == quote))
}

fn opens_field(source: &[u8], pos: usize, context: Context) -> bool {
    byte_at(source, pos) == b'{' && !(doubles_braces(context) && byte_at(source, pos + 1) == b'{')
}

fn closes_spec(source: &[u8], pos: usize, context: Context) -> bool {
    byte_at(source, pos) == b'}' && is_spec(context)
}

fn lex_string_end<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    context: Context,
) -> Result<(), LexError> {
    match context.part {
        Part::Text => {
            let width = if context.triple { 3 } else { 1 };
            let end = state.pos + width;
            emit(state, end_kind(context.interpolation), end);
            drop_context(state);
            Ok(())
        }
        Part::Field | Part::Spec | Part::ResumedSpec => {
            Err(LexError::UnexpectedByte { offset: state.pos })
        }
    }
}

fn open_field<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    context: Context,
) -> Result<(), LexError> {
    if context.fields >= MAX_NESTED_FIELDS {
        return Err(LexError::TooManyNestedFields { offset: state.pos });
    }
    let fields = context.fields + 1;
    open(state, TokenKind::Lbrace, b'}')?;
    let depth = state.depth;
    replace_top(state, with_part(context, depth, fields, Part::Field));
    Ok(())
}

fn close_field<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    context: Context,
) -> Result<(), LexError> {
    close(state, TokenKind::Rbrace, b'}')?;
    let depth = state.depth;
    if context.fields <= 1 {
        replace_top(state, with_part(context, depth, 0, Part::Text));
        return Ok(());
    }
    let fields = context.fields - 1;
    replace_top(state, with_part(context, depth, fields, Part::ResumedSpec));
    Ok(())
}

fn scan_text(source: &[u8], start: usize, context: Context) -> Result<usize, LexError> {
    let mut pos = start;
    let mut named = false;
    while pos < source.len() {
        if text_stops(source, pos, context, named) {
            return Ok(pos);
        }
        (pos, named) = skip_text_character(source, pos, context, named)?;
    }
    Err(unterminated(context))
}

fn text_stops(source: &[u8], pos: usize, context: Context, named: bool) -> bool {
    closes(source, pos, context)
        || opens_field(source, pos, context)
        || (!named && closes_spec(source, pos, context))
}

fn skip_text_character(
    source: &[u8],
    pos: usize,
    context: Context,
    named: bool,
) -> Result<(usize, bool), LexError> {
    let byte = source[pos];
    if byte == b'}' && named {
        return Ok((pos + 1, false));
    }
    if byte == b'{' || byte == b'}' {
        let end = skip_doubled_brace(source, pos, context)?;
        return Ok((end, false));
    }
    if byte == b'\\' {
        return skip_escape(source, pos, context, named);
    }
    if is_line_end(byte) && !context.triple {
        return Err(line_end_error(pos, context));
    }
    let end = character_end(source, pos, Literal::Text)?;
    Ok((end, named))
}

fn line_end_error(pos: usize, context: Context) -> LexError {
    if is_text(context) {
        unterminated(context)
    } else {
        LexError::UnexpectedByte { offset: pos }
    }
}

fn skip_doubled_brace(source: &[u8], pos: usize, context: Context) -> Result<usize, LexError> {
    if doubles_braces(context) && byte_at(source, pos + 1) == source[pos] {
        Ok(pos + 2)
    } else {
        Err(LexError::UnexpectedByte { offset: pos })
    }
}

fn skip_escape(
    source: &[u8],
    pos: usize,
    context: Context,
    named: bool,
) -> Result<(usize, bool), LexError> {
    let next = pos + 1;
    if next >= source.len() {
        return Err(unterminated(context));
    }
    let escaped = source[next];
    if escaped == b'{' || escaped == b'}' {
        return Ok((next, named));
    }
    if !context.raw && escaped == b'N' && byte_at(source, next + 1) == b'{' {
        return Ok((next + 2, true));
    }
    let end = character_end(source, next, Literal::Text)?;
    Ok((end, named))
}

#[inline]
pub(crate) fn lex_colon<const COMPACT: bool>(source: &[u8], state: &mut Lexer<COMPACT>) {
    let start = state.pos;
    let Some(context) = field_context(state) else {
        let (kind, width) = with_equal(
            byte_at(source, start + 1),
            TokenKind::Colon,
            TokenKind::ColonEqual,
            1,
        );
        emit(state, kind, start + width);
        return;
    };
    emit(state, TokenKind::Colon, start + 1);
    replace_top(
        state,
        with_part(context, context.depth, context.fields, Part::Spec),
    );
}

pub(crate) fn lex_exclamation<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    let start = state.pos;
    if byte_at(source, start + 1) == b'=' {
        emit(state, TokenKind::NotEqual, start + 2);
        return Ok(());
    }
    if state.context_levels > 0 {
        emit(state, TokenKind::Exclamation, start + 1);
        return Ok(());
    }
    Err(LexError::UnexpectedByte { offset: start })
}

#[inline]
pub(crate) fn lex_closing_brace<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    match field_context(state) {
        Some(context) => close_field(state, context),
        None => close(state, TokenKind::Rbrace, b'}'),
    }
}

#[inline]
pub(crate) fn lex_closing_bracket<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    kind: TokenKind,
    closing: u8,
) -> Result<(), LexError> {
    match field_context(state) {
        Some(_) => Err(LexError::UnmatchedBracket { offset: state.pos }),
        None => close(state, kind, closing),
    }
}
