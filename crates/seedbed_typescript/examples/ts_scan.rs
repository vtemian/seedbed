#[path = "ts_scan/file_info.rs"]
mod file_info;
#[path = "ts_scan/javascript.rs"]
mod javascript;
#[path = "ts_scan/tree.rs"]
mod tree;

use std::env;
use std::io::{self, Write};
use std::mem::discriminant;
use std::str::FromStr;

use seedbed_typescript::NameRole::{GenericType, Ordinary, Property};
use seedbed_typescript::Radix::{Binary, Decimal, Hex, Octal};
use seedbed_typescript::{
    DigitRun, EscapeForm, ExponentSign, Goal, IdentifierName, IdentifierUnit, LexError, MAX_DEPTH,
    Mode, NumericLiteral, Span, StringLiteral, StringQuote, StringUnitKind, TemplateDelimiter,
    TemplateLiteral, TemplateUnit, TemplateValue, Token, TokenKind, TriviaKind, Utf16Units,
    WordClass, WordHit, is_identifier_part, is_identifier_start, replay_string_unit,
    replay_template_unit, replay_unit, scan, scan_bigint, scan_binary_integer,
    scan_contextual_punctuator, scan_contextual_word, scan_decimal_integer, scan_digits,
    scan_division_punctuator, scan_exponent, scan_fraction, scan_hex_integer, scan_identifier_name,
    scan_identifier_part, scan_identifier_start, scan_jsx_attribute_string, scan_jsx_delimiter,
    scan_jsx_identifier, scan_jsx_text, scan_keyword, scan_legacy_integer,
    scan_line_terminator_sequence, scan_no_substitution_template, scan_numeric_literal,
    scan_octal_integer, scan_optional_chain_punctuator, scan_private_identifier, scan_punctuator,
    scan_regexp_body, scan_regexp_class, scan_regexp_escape, scan_regexp_flags,
    scan_regexp_literal, scan_source_character, scan_string_literal, scan_template_escape,
    scan_template_head, scan_template_middle, scan_template_tail, scan_type_close, scan_type_open,
    scan_type_prefix, scan_unicode_escape, scan_utf8_sequence, validate_utf8,
};

fn decimal<T: FromStr>(field: &str) -> io::Result<T> {
    if !field.as_bytes().iter().all(u8::is_ascii_digit) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    field.parse().map_err(|_| io::ErrorKind::InvalidData.into())
}

#[expect(clippy::too_many_lines, reason = "one arm per token kind")]
fn name(kind: TokenKind) -> &'static str {
    match kind {
        TokenKind::Identifier => "identifier",
        TokenKind::PrivateIdentifier => "privateIdentifier",
        TokenKind::NumericLiteral => "numericLiteral",
        TokenKind::BigIntLiteral => "bigIntLiteral",
        TokenKind::StringLiteral => "stringLiteral",
        TokenKind::Regex => "regex",
        TokenKind::KwBreak => "kwBreak",
        TokenKind::KwCase => "kwCase",
        TokenKind::KwCatch => "kwCatch",
        TokenKind::KwClass => "kwClass",
        TokenKind::KwConst => "kwConst",
        TokenKind::KwContinue => "kwContinue",
        TokenKind::KwDebugger => "kwDebugger",
        TokenKind::KwDefault => "kwDefault",
        TokenKind::KwDelete => "kwDelete",
        TokenKind::KwDo => "kwDo",
        TokenKind::KwElse => "kwElse",
        TokenKind::KwEnum => "kwEnum",
        TokenKind::KwExport => "kwExport",
        TokenKind::KwExtends => "kwExtends",
        TokenKind::KwFalse => "kwFalse",
        TokenKind::KwFinally => "kwFinally",
        TokenKind::KwFor => "kwFor",
        TokenKind::KwFunction => "kwFunction",
        TokenKind::KwIf => "kwIf",
        TokenKind::KwImport => "kwImport",
        TokenKind::KwIn => "kwIn",
        TokenKind::KwInstanceof => "kwInstanceof",
        TokenKind::KwNew => "kwNew",
        TokenKind::KwNull => "kwNull",
        TokenKind::KwReturn => "kwReturn",
        TokenKind::KwSuper => "kwSuper",
        TokenKind::KwSwitch => "kwSwitch",
        TokenKind::KwThis => "kwThis",
        TokenKind::KwThrow => "kwThrow",
        TokenKind::KwTrue => "kwTrue",
        TokenKind::KwTry => "kwTry",
        TokenKind::KwTypeof => "kwTypeof",
        TokenKind::KwVar => "kwVar",
        TokenKind::KwVoid => "kwVoid",
        TokenKind::KwWhile => "kwWhile",
        TokenKind::KwWith => "kwWith",
        TokenKind::KwImplements => "kwImplements",
        TokenKind::KwInterface => "kwInterface",
        TokenKind::KwLet => "kwLet",
        TokenKind::KwPackage => "kwPackage",
        TokenKind::KwPrivate => "kwPrivate",
        TokenKind::KwProtected => "kwProtected",
        TokenKind::KwPublic => "kwPublic",
        TokenKind::KwStatic => "kwStatic",
        TokenKind::KwYield => "kwYield",
        TokenKind::KwAbstract => "kwAbstract",
        TokenKind::KwAccessor => "kwAccessor",
        TokenKind::KwAs => "kwAs",
        TokenKind::KwAsserts => "kwAsserts",
        TokenKind::KwAssert => "kwAssert",
        TokenKind::KwAny => "kwAny",
        TokenKind::KwAsync => "kwAsync",
        TokenKind::KwAwait => "kwAwait",
        TokenKind::KwBoolean => "kwBoolean",
        TokenKind::KwConstructor => "kwConstructor",
        TokenKind::KwDeclare => "kwDeclare",
        TokenKind::KwGet => "kwGet",
        TokenKind::KwInfer => "kwInfer",
        TokenKind::KwIntrinsic => "kwIntrinsic",
        TokenKind::KwIs => "kwIs",
        TokenKind::KwKeyof => "kwKeyof",
        TokenKind::KwModule => "kwModule",
        TokenKind::KwNamespace => "kwNamespace",
        TokenKind::KwNever => "kwNever",
        TokenKind::KwOut => "kwOut",
        TokenKind::KwReadonly => "kwReadonly",
        TokenKind::KwRequire => "kwRequire",
        TokenKind::KwNumber => "kwNumber",
        TokenKind::KwObject => "kwObject",
        TokenKind::KwSatisfies => "kwSatisfies",
        TokenKind::KwSet => "kwSet",
        TokenKind::KwString => "kwString",
        TokenKind::KwSymbol => "kwSymbol",
        TokenKind::KwType => "kwType",
        TokenKind::KwUndefined => "kwUndefined",
        TokenKind::KwUnique => "kwUnique",
        TokenKind::KwUnknown => "kwUnknown",
        TokenKind::KwUsing => "kwUsing",
        TokenKind::KwFrom => "kwFrom",
        TokenKind::KwGlobal => "kwGlobal",
        TokenKind::KwBigint => "kwBigint",
        TokenKind::KwOverride => "kwOverride",
        TokenKind::KwOf => "kwOf",
        TokenKind::KwDefer => "kwDefer",
        TokenKind::LeftParen => "leftParen",
        TokenKind::RightParen => "rightParen",
        TokenKind::LeftBrace => "leftBrace",
        TokenKind::RightBrace => "rightBrace",
        TokenKind::LeftBracket => "leftBracket",
        TokenKind::RightBracket => "rightBracket",
        TokenKind::Comma => "comma",
        TokenKind::Colon => "colon",
        TokenKind::Semicolon => "semicolon",
        TokenKind::Dot => "dot",
        TokenKind::Ellipsis => "ellipsis",
        TokenKind::Question => "question",
        TokenKind::QuestionDot => "questionDot",
        TokenKind::At => "at",
        TokenKind::Backtick => "backtick",
        TokenKind::Hash => "hash",
        TokenKind::Less => "less",
        TokenKind::LessSlash => "lessSlash",
        TokenKind::Greater => "greater",
        TokenKind::LessEqual => "lessEqual",
        TokenKind::GreaterEqual => "greaterEqual",
        TokenKind::EqualEqual => "equalEqual",
        TokenKind::NotEqual => "notEqual",
        TokenKind::StrictEqual => "strictEqual",
        TokenKind::StrictNotEqual => "strictNotEqual",
        TokenKind::Arrow => "arrow",
        TokenKind::Plus => "plus",
        TokenKind::Minus => "minus",
        TokenKind::Star => "star",
        TokenKind::Power => "power",
        TokenKind::Slash => "slash",
        TokenKind::Percent => "percent",
        TokenKind::Increment => "increment",
        TokenKind::Decrement => "decrement",
        TokenKind::LeftShift => "leftShift",
        TokenKind::RightShift => "rightShift",
        TokenKind::UnsignedRightShift => "unsignedRightShift",
        TokenKind::Ampersand => "ampersand",
        TokenKind::Bar => "bar",
        TokenKind::Caret => "caret",
        TokenKind::Bang => "bang",
        TokenKind::Tilde => "tilde",
        TokenKind::LogicalAnd => "logicalAnd",
        TokenKind::LogicalOr => "logicalOr",
        TokenKind::Nullish => "nullish",
        TokenKind::Equal => "equal",
        TokenKind::PlusAssign => "plusAssign",
        TokenKind::MinusAssign => "minusAssign",
        TokenKind::StarAssign => "starAssign",
        TokenKind::PowerAssign => "powerAssign",
        TokenKind::SlashAssign => "slashAssign",
        TokenKind::PercentAssign => "percentAssign",
        TokenKind::LeftShiftAssign => "leftShiftAssign",
        TokenKind::RightShiftAssign => "rightShiftAssign",
        TokenKind::UnsignedRightShiftAssign => "unsignedRightShiftAssign",
        TokenKind::AmpersandAssign => "ampersandAssign",
        TokenKind::BarAssign => "barAssign",
        TokenKind::CaretAssign => "caretAssign",
        TokenKind::LogicalAndAssign => "logicalAndAssign",
        TokenKind::LogicalOrAssign => "logicalOrAssign",
        TokenKind::NullishAssign => "nullishAssign",
        TokenKind::NoSubstitutionTemplateLiteral => "noSubstitutionTemplateLiteral",
        TokenKind::TemplateHead => "templateHead",
        TokenKind::TemplateMiddle => "templateMiddle",
        TokenKind::TemplateTail => "templateTail",
        TokenKind::JsxText => "jsxText",
        TokenKind::JsxTextAllWhiteSpaces => "jsxTextAllWhiteSpaces",
        TokenKind::JsdocNamepath => "jsdocNamepath",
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
        LexError::MisplacedHashbang { offset } => ("misplacedHashbang", offset),
        LexError::ConflictMarker { offset } => ("conflictMarker", offset),
        LexError::UnexpectedEndOfText { offset } => ("unexpectedEndOfText", offset),
        LexError::UnterminatedUnicodeEscape { offset } => ("unterminatedUnicodeEscape", offset),
        LexError::NumericSeparator { offset } => ("numericSeparator", offset),
        LexError::ConsecutiveNumericSeparators { offset } => {
            ("consecutiveNumericSeparators", offset)
        }
        LexError::DigitExpected { offset } => ("digitExpected", offset),
        LexError::BinaryDigitExpected { offset } => ("binaryDigitExpected", offset),
        LexError::OctalDigitExpected { offset } => ("octalDigitExpected", offset),
        LexError::HexDigitExpected { offset } => ("hexDigitExpected", offset),
        LexError::LegacyOctal { offset } => ("legacyOctal", offset),
        LexError::IdentifierAfterNumber { offset } => ("identifierAfterNumber", offset),
        LexError::BigintExponent { offset } => ("bigintExponent", offset),
        LexError::BigintFraction { offset } => ("bigintFraction", offset),
        LexError::UnterminatedString { offset } => ("unterminatedString", offset),
        LexError::UnicodeOutOfRange { offset } => ("unicodeOutOfRange", offset),
        LexError::LegacyOctalEscape { offset } => ("legacyOctalEscape", offset),
        LexError::NonOctalDecimalEscape { offset } => ("nonOctalDecimalEscape", offset),
        LexError::UnterminatedTemplate { offset } => ("unterminatedTemplate", offset),
        LexError::UnexpectedJsxRightBrace { offset } => ("unexpectedJsxRightBrace", offset),
        LexError::UnexpectedJsxGreater { offset } => ("unexpectedJsxGreater", offset),
        LexError::NonTextFile => ("nonTextFile", 0),
    }
}

fn diagnostic(error: LexError) -> String {
    let (kind, offset) = lex_error(error);
    format!("{kind}:{offset}")
}

fn utf8_row(bytes: &[u8], pos: usize) -> String {
    let sequence = match scan_utf8_sequence(bytes, pos) {
        Some((value, width)) => format!("{value}:{width}"),
        None => String::from("none"),
    };
    let character = match scan_source_character(bytes, pos) {
        Ok(Some(step)) => format!("{}:{}", step.value, step.next),
        Ok(None) => String::from("eof"),
        Err(error) => diagnostic(error),
    };
    let validation = match validate_utf8(bytes, pos) {
        Ok(()) => String::from("ok"),
        Err(error) => diagnostic(error),
    };
    format!("{sequence}\t{character}\t{validation}")
}

fn unit_field(value: u32, next: usize, escape: Option<EscapeForm>) -> String {
    let form = match escape {
        None => "raw",
        Some(EscapeForm::Fixed) => "fixed",
        Some(EscapeForm::Braced) => "braced",
    };
    format!("{value}:{next}:{form}")
}

fn identifier_field(result: &Result<Option<IdentifierUnit>, LexError>) -> String {
    match result {
        Ok(Some(unit)) => unit_field(unit.value, unit.next, unit.escape),
        Ok(None) => String::from("none"),
        Err(error) => diagnostic(*error),
    }
}

fn unit_row(bytes: &[u8], pos: usize) -> String {
    let escape = match scan_unicode_escape(bytes, pos) {
        Some(step) => unit_field(step.value, step.next, Some(step.form)),
        None => String::from("none"),
    };
    let start = identifier_field(&scan_identifier_start(bytes, pos));
    let part = identifier_field(&scan_identifier_part(bytes, pos));
    format!("{escape}\t{start}\t{part}")
}

fn name_value(bytes: &[u8], id: &IdentifierName) -> io::Result<String> {
    let start = id.span.start;
    let stop = id.span.stop;
    if start >= stop || stop > bytes.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut values = Vec::new();
    let mut pos = start;
    while pos < stop {
        let unit = replay_unit(bytes, pos, stop).ok_or(io::ErrorKind::InvalidData)?;
        if unit.next <= pos || unit.next > stop || char::from_u32(unit.value).is_none() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        values.push(unit.value.to_string());
        pos = unit.next;
    }
    let fixed = u8::from(id.info.fixed);
    let braced = u8::from(id.info.braced);
    Ok(format!(
        "{start}:{stop}:{fixed}:{braced}:{}",
        values.join(",")
    ))
}

fn name_field(
    bytes: &[u8],
    result: &Result<Option<IdentifierName>, LexError>,
) -> io::Result<String> {
    match result {
        Ok(Some(id)) => name_value(bytes, id),
        Ok(None) => Ok(String::from("none")),
        Err(error) => Ok(diagnostic(*error)),
    }
}

fn word_field(bytes: &[u8], result: &Result<Option<WordHit>, LexError>) -> io::Result<String> {
    let hit = match result {
        Ok(Some(hit)) => hit,
        Ok(None) => return Ok(String::from("none")),
        Err(error) => return Ok(diagnostic(*error)),
    };
    let category = match hit.category {
        WordClass::Reserved => "reserved",
        WordClass::FutureReserved => "futureReserved",
        WordClass::Contextual => "contextual",
    };
    let kind = name(hit.kind);
    let [ordinary, property, generic] =
        [Ordinary, Property, GenericType].map(|role| u8::from(role.accepts(hit.kind)));
    let value = name_value(bytes, &hit.identifier)?;
    Ok(format!(
        "{kind}:{category}:{ordinary}{property}{generic}:{value}"
    ))
}

fn names_row(bytes: &[u8], pos: usize) -> io::Result<String> {
    Ok([
        name_field(bytes, &scan_identifier_name(bytes, pos))?,
        name_field(bytes, &scan_jsx_identifier(bytes, pos))?,
        name_field(bytes, &scan_private_identifier(bytes, pos))?,
        word_field(bytes, &scan_keyword(bytes, pos))?,
        word_field(bytes, &scan_contextual_word(bytes, pos))?,
    ]
    .join("\t"))
}

fn digit_field(result: &Result<Option<DigitRun>, LexError>) -> String {
    match result {
        Ok(Some(run)) => format!("{}:{}", run.stop, u8::from(run.separated)),
        Ok(None) => String::from("none"),
        Err(error) => diagnostic(*error),
    }
}

fn digits_row(bytes: &[u8], pos: usize) -> String {
    [Binary, Octal, Decimal, Hex]
        .map(|radix| digit_field(&scan_digits(bytes, pos, radix)))
        .join("\t")
}

fn prefixed_row(bytes: &[u8], pos: usize) -> String {
    [scan_binary_integer, scan_octal_integer, scan_hex_integer]
        .map(|reader| digit_field(&reader(bytes, pos)))
        .join("\t")
}

fn sign_field(sign: ExponentSign) -> &'static str {
    match sign {
        ExponentSign::Unsigned => "unsigned",
        ExponentSign::Plus => "plus",
        ExponentSign::Minus => "minus",
    }
}

fn decimal_row(bytes: &[u8], pos: usize) -> String {
    let exponent = match scan_exponent(bytes, pos) {
        Ok(Some(e)) => format!(
            "{}:{}:{}",
            e.stop,
            u8::from(e.separated),
            sign_field(e.sign)
        ),
        Ok(None) => String::from("none"),
        Err(error) => diagnostic(error),
    };
    let legacy = scan_legacy_integer(bytes, pos).map_or_else(
        || String::from("none"),
        |run| format!("{}:{}", run.stop, u8::from(run.octal)),
    );
    [
        digit_field(&scan_decimal_integer(bytes, pos)),
        digit_field(&scan_fraction(bytes, pos)),
        exponent,
        legacy,
    ]
    .join("\t")
}

fn number_field(result: &Result<Option<NumericLiteral>, LexError>) -> String {
    let n = match result {
        Ok(Some(n)) => n,
        Ok(None) => return String::from("none"),
        Err(error) => return diagnostic(*error),
    };
    let base = match n.radix {
        Binary => 2,
        Octal => 8,
        Decimal => 10,
        Hex => 16,
    };
    let sign = n.exponent.map_or("none", sign_field);
    format!(
        "{}:{base}:{}:{}:{sign}:{}",
        n.stop,
        u8::from(n.separated),
        u8::from(n.fraction),
        u8::from(n.bigint)
    )
}

fn numbers_row(bytes: &[u8], pos: usize) -> String {
    [scan_numeric_literal, scan_bigint]
        .map(|reader| number_field(&reader(bytes, pos)))
        .join("\t")
}

fn quote_byte(quote: StringQuote) -> u8 {
    match quote {
        StringQuote::Single => b'\'',
        StringQuote::Double => b'"',
    }
}

fn append_utf16(values: &mut Vec<String>, units: &Utf16Units) -> io::Result<()> {
    match units {
        Utf16Units::Empty => {}
        Utf16Units::Single(value @ 0..=0xFFFF) => values.push(value.to_string()),
        Utf16Units::Pair(high @ 0xD800..=0xDBFF, low @ 0xDC00..=0xDFFF) => {
            values.extend([high.to_string(), low.to_string()]);
        }
        Utf16Units::Single(_) | Utf16Units::Pair(..) => {
            return Err(io::ErrorKind::InvalidData.into());
        }
    }
    Ok(())
}

fn string_value(bytes: &[u8], literal: &StringLiteral) -> io::Result<String> {
    let start = literal.span.start;
    let stop = literal.span.stop;
    let quote = quote_byte(literal.quote);
    if stop.saturating_sub(start) < 2
        || stop > bytes.len()
        || bytes[start] != quote
        || bytes[stop - 1] != quote
    {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut values = Vec::new();
    let mut cursor = start + 1;
    while cursor < stop - 1 {
        let unit = replay_string_unit(bytes, cursor, stop - 1, literal.quote)
            .ok_or(io::ErrorKind::InvalidData)?;
        if unit.next <= cursor || unit.next >= stop {
            return Err(io::ErrorKind::InvalidData.into());
        }
        append_utf16(&mut values, &unit.units)?;
        cursor = unit.next;
    }
    Ok(values.join(","))
}

fn strings_row(bytes: &[u8], pos: usize) -> io::Result<String> {
    let literal = match scan_string_literal(bytes, pos) {
        Ok(Some(literal)) => literal,
        Ok(None) => return Ok(String::from("none")),
        Err(error) => return Ok(diagnostic(error)),
    };
    let start = literal.span.start;
    if start != pos {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let stop = literal.span.stop;
    let quote = quote_byte(literal.quote);
    let value = string_value(bytes, &literal)?;
    let flags = literal.flags;
    let [fixed, braced, hex] = [flags.fixed, flags.braced, flags.hex].map(u8::from);
    Ok(format!(
        "{start}:{stop}:{quote}:{fixed}:{braced}:{hex}:{value}"
    ))
}

fn template_field(
    start: usize,
    stop: usize,
    flags: [bool; 3],
    issue: Option<LexError>,
    values: &[String],
) -> String {
    let [fixed, braced, hex] = flags.map(u8::from);
    let issue = match issue {
        None => String::from("-"),
        Some(error) => {
            let (kind, offset) = lex_error(error);
            format!("{kind}@{offset}")
        }
    };
    let units = values.join(",");
    format!("{start}:{stop}:{fixed}:{braced}:{hex}:{issue}:{units}")
}

fn append_raw(values: &mut Vec<String>, bytes: &[u8], pos: usize, span: Span) -> io::Result<()> {
    if span.start != pos || span.stop <= pos || span.stop > bytes.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let raw = &bytes[pos..span.stop];
    if !raw.is_ascii() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    values.extend(raw.iter().map(u8::to_string));
    Ok(())
}

fn template_escape_row(bytes: &[u8], pos: usize, tagged: bool) -> io::Result<String> {
    let mut values = Vec::new();
    let unit = match scan_template_escape(bytes, pos, tagged) {
        Ok(Some(TemplateUnit::Decoded(u))) => u,
        Ok(Some(TemplateUnit::Invalid { span, issue })) => {
            append_raw(&mut values, bytes, pos, span)?;
            return Ok(template_field(
                pos,
                span.stop,
                [false; 3],
                Some(issue),
                &values,
            ));
        }
        Ok(None) => return Ok(String::from("none")),
        Err(error) => return Ok(diagnostic(error)),
    };
    let flags = [
        matches!(unit.kind, StringUnitKind::Fixed),
        matches!(unit.kind, StringUnitKind::Braced),
        matches!(unit.kind, StringUnitKind::Hex),
    ];
    if pos >= unit.next || unit.next > bytes.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    match unit.value {
        None => {}
        Some(value @ 0..=0xFFFF) => values.push(value.to_string()),
        Some(value) => {
            let scalar = char::from_u32(value).ok_or(io::ErrorKind::InvalidData)?;
            values.extend(scalar.encode_utf16(&mut [0; 2]).iter().map(u16::to_string));
        }
    }
    Ok(template_field(pos, unit.next, flags, None, &values))
}

fn template_value(bytes: &[u8], literal: &TemplateLiteral) -> io::Result<Vec<String>> {
    let open = if literal.continuation { b'}' } else { b'`' };
    let close: &[u8] = match literal.delimiter {
        TemplateDelimiter::Backtick => b"`",
        TemplateDelimiter::Substitution => b"${",
    };
    let Span { start, stop } = literal.span;
    if stop.saturating_sub(start) <= close.len()
        || stop > bytes.len()
        || bytes[start] != open
        || &bytes[stop - close.len()..stop] != close
    {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut values = Vec::new();
    let mut cursor = start + 1;
    let end = stop - close.len();
    while cursor < end {
        let next = match replay_template_unit(bytes, cursor, end) {
            Some(TemplateValue::Decoded(u)) => {
                append_utf16(&mut values, &u.units)?;
                u.next
            }
            Some(TemplateValue::Raw(span)) => {
                append_raw(&mut values, bytes, cursor, span)?;
                span.stop
            }
            None => return Err(io::ErrorKind::InvalidData.into()),
        };
        if next <= cursor || next > end {
            return Err(io::ErrorKind::InvalidData.into());
        }
        cursor = next;
    }
    Ok(values)
}

fn templates_row(bytes: &[u8], pos: usize, part: &str, bit: &str) -> io::Result<String> {
    let tagged = match bit {
        "0" => false,
        "1" => true,
        _ => return Err(io::ErrorKind::InvalidData.into()),
    };
    let result = match part {
        "escape" => return template_escape_row(bytes, pos, tagged),
        "noSubstitution" => scan_no_substitution_template(bytes, pos, tagged),
        "head" => scan_template_head(bytes, pos, tagged),
        "middle" => scan_template_middle(bytes, pos, tagged),
        "tail" => scan_template_tail(bytes, pos, tagged),
        _ => return Err(io::ErrorKind::InvalidData.into()),
    };
    let t = match result {
        Ok(Some(t)) => t,
        Ok(None) => return Ok(String::from("none")),
        Err(error) => return Ok(diagnostic(error)),
    };
    if t.span.start != pos
        || t.continuation != matches!(part, "middle" | "tail")
        || matches!(t.delimiter, TemplateDelimiter::Backtick)
            != matches!(part, "noSubstitution" | "tail")
    {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let values = template_value(bytes, &t)?;
    let f = t.flags.escapes;
    Ok(template_field(
        pos,
        t.span.stop,
        [f.fixed, f.braced, f.hex],
        t.flags.issue,
        &values,
    ))
}

fn end_field(stop: Option<usize>) -> String {
    stop.map_or_else(|| String::from("none"), |end| end.to_string())
}

fn regex_row(bytes: &[u8], pos: usize, rule: &str, origin: usize) -> io::Result<String> {
    let result = match rule {
        "literal" => {
            let literal = match scan_regexp_literal(bytes, pos) {
                Ok(Some(literal)) => literal,
                Ok(None) => return Ok(end_field(None)),
                Err(error) => return Ok(diagnostic(error)),
            };
            let start = literal.span.start;
            let close = literal.close;
            let stop = literal.span.stop;
            if start != pos
                || close.saturating_sub(start) < 2
                || close >= stop
                || stop > bytes.len()
                || bytes[start] != b'/'
                || bytes[close] != b'/'
            {
                return Err(io::ErrorKind::InvalidData.into());
            }
            return Ok(format!("{start}:{close}:{stop}"));
        }
        "body" => scan_regexp_body(bytes, origin, pos).map(Some),
        "flags" => scan_regexp_flags(bytes, pos).map(Some),
        "class" => scan_regexp_class(bytes, origin, pos),
        "escape" => scan_regexp_escape(bytes, origin, pos),
        _ => return Err(io::ErrorKind::InvalidData.into()),
    };
    Ok(result.map_or_else(diagnostic, end_field))
}

fn punctuator_field(hit: Option<(TokenKind, usize)>) -> String {
    match hit {
        Some((kind, stop)) => format!("{}:{stop}", name(kind)),
        None => String::from("none"),
    }
}

fn jsx_row(bytes: &[u8], pos: usize) -> String {
    let delimiter = punctuator_field(scan_jsx_delimiter(bytes, pos));
    let attribute = match scan_jsx_attribute_string(bytes, pos) {
        Ok(Some(Span { start, stop })) => format!("{start}:{stop}"),
        Ok(None) => String::from("none"),
        Err(error) => diagnostic(error),
    };
    let text = match scan_jsx_text(bytes, pos) {
        Ok(Some(item)) => {
            let Span { start, stop } = item.span;
            format!("{start}:{stop}:{}", u8::from(item.all_white_spaces))
        }
        Ok(None) => String::from("none"),
        Err(error) => diagnostic(error),
    };
    format!("{delimiter}\t{attribute}\t{text}")
}

fn punctuation_row(bytes: &[u8], pos: usize, goal: Goal, mode: Mode) -> String {
    [
        punctuator_field(scan_punctuator(bytes, pos, mode)),
        punctuator_field(scan_contextual_punctuator(bytes, pos, goal, mode)),
        end_field(scan_optional_chain_punctuator(bytes, pos)),
        punctuator_field(scan_division_punctuator(bytes, pos)),
        end_field(scan_type_open(bytes, pos, mode)),
        end_field(scan_type_close(bytes, pos)),
        punctuator_field(scan_type_prefix(bytes, pos)),
    ]
    .join("\t")
}

fn parse_goal(name: &str) -> io::Result<Goal> {
    match name {
        "normal" => Ok(Goal::Normal),
        "regex" => Ok(Goal::Regex),
        "typeDelimiter" => Ok(Goal::TypeDelimiter),
        "jsxTag" => Ok(Goal::JsxTag),
        "templateStart" => Ok(Goal::TemplateStart),
        "templateContinuation" => Ok(Goal::TemplateContinuation),
        "taggedTemplateContinuation" => Ok(Goal::TaggedTemplateContinuation),
        "jsxChild" => Ok(Goal::JsxChild),
        "jsxAttribute" => Ok(Goal::JsxAttribute),
        "jsdocNamepath" => Ok(Goal::JsdocNamepath),
        _ => Err(io::ErrorKind::InvalidData.into()),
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
            TriviaKind::Hashbang => ("hashbang", ""),
            TriviaKind::LineTerminator => ("lineTerminator", ""),
            TriviaKind::BlockComment { has_line_break } => {
                ("blockComment", if has_line_break { ":1" } else { ":0" })
            }
        };
        let start = item.span.start.to_string();
        let stop = item.span.stop.to_string();
        trivia.push([kind, "@", &start, ":", &stop, suffix].concat());
    }
    let mut row = [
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
    .join("\t");
    if token.flags.fixed || token.flags.braced {
        for flag in [token.flags.fixed, token.flags.braced] {
            row.push('\t');
            row.push(if flag { '1' } else { '0' });
        }
    }
    Ok(row)
}

fn main() -> io::Result<()> {
    if env::args_os().skip(1).eq(["js-corpus"]) {
        return javascript::rows();
    }
    if env::args_os().skip(1).eq(["file-info"]) {
        return file_info::rows();
    }
    if env::args_os().skip(1).eq(["depth"]) {
        return writeln!(io::stdout().lock(), "{MAX_DEPTH}");
    }
    if env::args_os().skip(1).eq(["unicode"]) {
        let classes: Vec<u8> = (0..=0x10_FFFF)
            .map(|code| {
                u8::from(is_identifier_start(code)) | (u8::from(is_identifier_part(code)) << 1)
            })
            .collect();
        return io::stdout().lock().write_all(&classes);
    }
    scan_rows()
}

fn scan_rows() -> io::Result<()> {
    let punct = env::args_os().skip(1).eq(["punct"]);
    let rule = env::args_os().skip(1).eq(["rule"]);
    let has_mode = punct || rule || env::args_os().skip(1).eq(["scan"]);
    let utf8 = env::args_os().skip(1).eq(["utf8"]);
    let unit = env::args_os().skip(1).eq(["unit"]);
    let names = env::args_os().skip(1).eq(["names"]);
    let jsx = env::args_os().skip(1).eq(["jsx"]);
    let digits = env::args_os().skip(1).eq(["digits"]);
    let prefixed = env::args_os().skip(1).eq(["prefixed"]);
    let decimal_mode = env::args_os().skip(1).eq(["decimal"]);
    let numbers = env::args_os().skip(1).eq(["numbers"]);
    let strings = env::args_os().skip(1).eq(["strings"]);
    let regex = env::args_os().skip(1).eq(["regex"]);
    let templates = env::args_os().skip(1).eq(["templates"]);
    let line_mode = env::args_os().skip(1).eq(["line"]);
    let numeric = digits || prefixed || decimal_mode || numbers;
    let literals = numeric || strings || regex || templates;
    if !(has_mode || utf8 || unit || names || jsx || literals || line_mode) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: ts_scan line|utf8|unicode|unit|names|jsx|digits|prefixed|decimal|numbers|strings|regex|templates|scan|punct|rule|depth|file-info|js-corpus",
        ));
    }
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let line = line?;
        let mut fields = line.split(' ');
        let request = if has_mode {
            let mode = match fields.next() {
                Some("ts") => Mode::Ts,
                Some("tsx") => Mode::Tsx,
                _ => return Err(io::ErrorKind::InvalidData.into()),
            };
            Some((mode, fields.next().ok_or(io::ErrorKind::InvalidData)?))
        } else {
            None
        };
        let part_request = if regex || templates {
            let name = fields.next().ok_or(io::ErrorKind::InvalidData)?;
            let field = fields.next().ok_or(io::ErrorKind::InvalidData)?;
            Some((name, field))
        } else {
            None
        };
        let pos = decimal(fields.next().ok_or(io::ErrorKind::InvalidData)?)?;
        let bytes = fields.map(decimal).collect::<io::Result<Vec<u8>>>()?;
        let row = if let Some((mode, name)) = request {
            if rule {
                tree::rule_row(&bytes, pos, mode, name)?
            } else if punct {
                punctuation_row(&bytes, pos, parse_goal(name)?, mode)
            } else {
                let goal = parse_goal(name)?;
                scan_row(scan(&bytes, pos, goal, mode).as_ref(), goal)?
            }
        } else if let Some((name, field)) = part_request {
            if templates {
                templates_row(&bytes, pos, name, field)?
            } else {
                regex_row(&bytes, pos, name, decimal(field)?)?
            }
        } else if utf8 {
            utf8_row(&bytes, pos)
        } else if unit {
            unit_row(&bytes, pos)
        } else if names {
            names_row(&bytes, pos)?
        } else if jsx {
            jsx_row(&bytes, pos)
        } else if digits {
            digits_row(&bytes, pos)
        } else if prefixed {
            prefixed_row(&bytes, pos)
        } else if decimal_mode {
            decimal_row(&bytes, pos)
        } else if numbers {
            numbers_row(&bytes, pos)
        } else if strings {
            strings_row(&bytes, pos)?
        } else {
            end_field(scan_line_terminator_sequence(&bytes, pos))
        };
        output.write_all(row.as_bytes())?;
        output.write_all(b"\n")?;
    }
    output.flush()
}

#[cfg(test)]
mod tests {
    use super::{
        Goal, LexError, Mode, diagnostic, jsx_row, scan, scan_row, scan_string_literal,
        string_value, template_value, templates_row,
    };
    use seedbed_typescript::{Span, StringQuote, TokenFlags, scan_template_head};
    use std::io::ErrorKind;

    #[test]
    fn jsx_columns_report_each_reader_at_the_same_byte() {
        assert_eq!(jsx_row(b"x</", 1), "lessSlash:3\tnone\tnone");
        assert_eq!(jsx_row(b"x'v'{", 1), "none\t1:4\t1:4:0");
        assert_eq!(jsx_row(b"x \n<", 1), "none\tnone\t1:3:1");
        assert_eq!(
            jsx_row(b"x'>", 1),
            "none\tunterminatedString:3\tunexpectedJsxGreater:2"
        );
    }

    #[test]
    fn template_replay_requires_both_delimiters_and_whole_units() {
        let bytes = br"`\8\uD800${x}";
        let Ok(Some(mut head)) = scan_template_head(bytes, 0, true) else {
            panic!("expected tagged head");
        };
        assert_eq!(template_value(bytes, &head).unwrap(), ["92", "56", "55296"]);
        head.continuation = true;
        assert_eq!(
            template_value(bytes, &head).unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        head.continuation = false;
        for stop in [0, 2, 8, 10, bytes.len() + 1] {
            head.span.stop = stop;
            assert_eq!(
                template_value(bytes, &head).unwrap_err().kind(),
                ErrorKind::InvalidData
            );
        }
        head.span.stop = 4;
        assert_eq!(
            template_value(br"`\${", &head).unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        for (part, bit) in [("head", "2"), ("escape", "01"), ("unknown", "1")] {
            assert_eq!(
                templates_row(bytes, 0, part, bit).unwrap_err().kind(),
                ErrorKind::InvalidData
            );
        }
    }

    #[test]
    fn string_value_preserves_utf16_units() {
        for (src, expected) in [
            ("x'';", ""),
            ("x\"a\\\r\nb\";", "97,98"),
            ("x'🍐';", "55356,57168"),
            (r"x'\uD800';", "55296"),
            (r"x'\u{DFFF}';", "57343"),
        ] {
            let bytes = src.as_bytes();
            let Ok(Some(literal)) = scan_string_literal(bytes, 1) else {
                panic!("expected a string literal in {src:?}");
            };
            assert_eq!(string_value(bytes, &literal).unwrap(), expected);
        }
    }

    #[test]
    fn string_value_rejects_clipped_escapes_and_invalid_spans() {
        let bytes = br"x'a\'b'";
        let Ok(Some(mut literal)) = scan_string_literal(bytes, 1) else {
            panic!("expected a string literal");
        };
        assert_eq!(string_value(bytes, &literal).unwrap(), "97,39,98");
        for (start, stop) in [(1, 5), (1, 2), (1, 0), (1, 8), (0, 7), (1, 6)] {
            literal.span = Span { start, stop };
            assert_eq!(
                string_value(bytes, &literal).unwrap_err().kind(),
                ErrorKind::InvalidData
            );
        }
        literal.span = Span { start: 1, stop: 7 };
        literal.quote = StringQuote::Double;
        assert_eq!(
            string_value(bytes, &literal).unwrap_err().kind(),
            ErrorKind::InvalidData
        );
    }

    #[test]
    fn numeric_diagnostics_preserve_names_and_byte_offsets() {
        for (error, expected) in [
            (
                LexError::NumericSeparator { offset: 1 },
                "numericSeparator:1",
            ),
            (
                LexError::ConsecutiveNumericSeparators { offset: 2 },
                "consecutiveNumericSeparators:2",
            ),
            (LexError::DigitExpected { offset: 3 }, "digitExpected:3"),
            (
                LexError::BinaryDigitExpected { offset: 4 },
                "binaryDigitExpected:4",
            ),
            (
                LexError::OctalDigitExpected { offset: 5 },
                "octalDigitExpected:5",
            ),
            (
                LexError::HexDigitExpected { offset: 6 },
                "hexDigitExpected:6",
            ),
            (LexError::LegacyOctal { offset: 7 }, "legacyOctal:7"),
            (
                LexError::IdentifierAfterNumber { offset: 8 },
                "identifierAfterNumber:8",
            ),
            (LexError::BigintExponent { offset: 9 }, "bigintExponent:9"),
            (LexError::BigintFraction { offset: 10 }, "bigintFraction:10"),
        ] {
            assert_eq!(diagnostic(error), expected);
        }
    }

    #[test]
    fn text_diagnostics_preserve_names_and_byte_offsets() {
        for (error, expected) in [
            (
                LexError::UnterminatedString { offset: 1 },
                "unterminatedString:1",
            ),
            (
                LexError::UnicodeOutOfRange { offset: 2 },
                "unicodeOutOfRange:2",
            ),
            (
                LexError::LegacyOctalEscape { offset: 3 },
                "legacyOctalEscape:3",
            ),
            (
                LexError::NonOctalDecimalEscape { offset: 4 },
                "nonOctalDecimalEscape:4",
            ),
            (
                LexError::UnterminatedTemplate { offset: 5 },
                "unterminatedTemplate:5",
            ),
            (
                LexError::UnexpectedJsxRightBrace { offset: 7 },
                "unexpectedJsxRightBrace:7",
            ),
            (
                LexError::UnexpectedJsxGreater { offset: 10 },
                "unexpectedJsxGreater:10",
            ),
        ] {
            assert_eq!(diagnostic(error), expected);
        }
    }

    #[test]
    fn scan_row_reports_non_text_files_at_byte_zero_after_trivia() {
        let bytes = "x;/*🍐*/\u{fffd}z".as_bytes();
        let result = scan(bytes, 2, Goal::Normal, Mode::Tsx);
        assert_eq!(
            scan_row(result.as_ref(), Goal::Normal).unwrap(),
            "error\tnonTextFile\t0"
        );
    }

    #[test]
    fn scan_row_appends_both_escape_flags_only_for_escaped_tokens() {
        let mut token = scan(b" if", 0, Goal::Normal, Mode::Ts).ok().unwrap();
        for (fixed, braced, stop, expected) in [
            (false, false, 3, "kwIf\t1\t3\t0\tspace@0:1"),
            (true, false, 8, "kwIf\t1\t8\t0\tspace@0:1\t1\t0"),
            (false, true, 8, "kwIf\t1\t8\t0\tspace@0:1\t0\t1"),
            (true, true, 13, "kwIf\t1\t13\t0\tspace@0:1\t1\t1"),
        ] {
            token.flags = TokenFlags { fixed, braced };
            token.span.stop = stop;
            assert_eq!(scan_row(Ok(&token), token.goal).unwrap(), expected);
        }
    }
}
