use std::borrow::Cow;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Error {
    UnmatchedBracket,
    MissingStartBracket,
    RecursionExceeded,
    UnknownConversion,
    EmptyAttribute,
    MissingRightBracket,
    InvalidCharacterAfterRightBracket,
}

impl Error {
    pub(super) fn message(self) -> &'static str {
        match self {
            Error::UnmatchedBracket => "a single { in the format string",
            Error::MissingStartBracket => "a single } in the format string",
            Error::RecursionExceeded => "placeholders are nested too deeply",
            Error::UnknownConversion => "unknown conversion",
            Error::EmptyAttribute => "empty attribute in the format string",
            Error::MissingRightBracket => "expected } before the end of the string",
            Error::InvalidCharacterAfterRightBracket => "only . or [ may follow ] in a field name",
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Field<'text> {
    pub(super) name: &'text str,
    pub(super) conversion: Option<char>,
    pub(super) spec: &'text str,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Part<'text> {
    Literal(Cow<'text, str>),
    Field(Field<'text>),
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Argument<'text> {
    Automatic,
    Index(usize),
    Keyword(&'text str),
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Accessor<'text> {
    Attribute(&'text str),
    Index(usize),
    Key(&'text str),
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct FieldName<'text> {
    pub(super) argument: Argument<'text>,
    pub(super) accessors: Vec<Accessor<'text>>,
}

#[derive(Debug, PartialEq, Eq, Default)]
pub(super) struct Summary<'text> {
    pub(super) automatic: usize,
    pub(super) indices: Vec<usize>,
    pub(super) keywords: Vec<&'text str>,
    pub(super) nested: bool,
}

impl<'text> Summary<'text> {
    fn count(&mut self, name: &'text str) -> Result<(), Error> {
        match field_name(name)?.argument {
            Argument::Automatic => self.automatic += 1,
            Argument::Index(index) => self.indices.push(index),
            Argument::Keyword(keyword) => self.keywords.push(keyword),
        }
        Ok(())
    }
}

pub(super) fn summary(text: &str) -> Result<Summary<'_>, Error> {
    let mut summary = Summary::default();
    for part in parse(text)? {
        let Part::Field(field) = part else {
            continue;
        };
        summary.count(field.name)?;
        for nested in parse(field.spec)? {
            if let Part::Field(inner) = nested {
                summary.count(inner.name)?;
                summary.nested = true;
            }
        }
    }
    Ok(summary)
}

pub(super) fn parse(text: &str) -> Result<Vec<Part<'_>>, Error> {
    let mut parts = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (part, after) = match literal(rest) {
            Some((found, after)) => (Part::Literal(found), after),
            None => field(rest)?,
        };
        parts.push(part);
        rest = after;
    }
    Ok(parts)
}

fn literal(text: &str) -> Option<(Cow<'_, str>, &str)> {
    let mut found = String::new();
    let mut rest = text;
    let mut escaping = false;
    while let Some(character) = rest.chars().next() {
        if escaping && let Some(width) = unicode_name(rest) {
            let (name, after) = rest.split_at(width);
            found.push_str(name);
            rest = after;
            escaping = false;
            continue;
        }
        let mut after = rest.strip_prefix(character).unwrap_or_default();
        if character == '{' || character == '}' {
            let Some(doubled) = after.strip_prefix(character) else {
                break;
            };
            after = doubled;
        }
        found.push(character);
        rest = after;
        escaping = character == '\\' && !escaping;
    }
    if found.is_empty() {
        return None;
    }
    let read = text.strip_suffix(rest).unwrap_or_default();
    let found = if found == read {
        Cow::Borrowed(read)
    } else {
        Cow::Owned(found)
    };
    Some((found, rest))
}

fn unicode_name(text: &str) -> Option<usize> {
    let close = text.strip_prefix("N{")?.find('}')?;
    Some(close + "N{}".len())
}

fn field(text: &str) -> Result<(Part<'_>, &str), Error> {
    let inside = text.strip_prefix('{').ok_or(Error::MissingStartBracket)?;
    let mut nested = false;
    for (at, character) in inside.char_indices() {
        if character == '{' {
            if nested {
                return Err(Error::RecursionExceeded);
            }
            nested = true;
        } else if character == '}' {
            if nested {
                nested = false;
                continue;
            }
            let (body, rest) = inside.split_at(at);
            let rest = rest.strip_prefix('}').unwrap_or_default();
            return Ok((Part::Field(placeholder(body)?), rest));
        }
    }
    Err(Error::UnmatchedBracket)
}

fn placeholder(body: &str) -> Result<Field<'_>, Error> {
    let (head, spec) = body.split_once(':').unwrap_or((body, ""));
    let Some((name, conversion)) = head.split_once('!') else {
        return Ok(Field {
            name: head,
            conversion: None,
            spec,
        });
    };
    let mut characters = conversion.chars();
    match (characters.next(), characters.next()) {
        (Some(conversion), None) => Ok(Field {
            name,
            conversion: Some(conversion),
            spec,
        }),
        (_, _) => Err(Error::UnknownConversion),
    }
}

pub(super) fn unknown_types(spec: &str) -> Vec<char> {
    let Some(nested) = nested_fields(spec) else {
        return Vec::new();
    };
    if nested.is_empty() {
        return unknown_type(spec).into_iter().collect();
    }
    nested.into_iter().filter_map(unknown_type).collect()
}

fn nested_fields(spec: &str) -> Option<Vec<&str>> {
    let mut nested = Vec::new();
    let mut rest = spec;
    while let Some(at) = rest.find('{') {
        let inside = rest.split_at(at).1.strip_prefix('{')?;
        let end = inside.find(['{', '}'])?;
        let (body, after) = inside.split_at(end);
        let after = after.strip_prefix('}')?;
        nested.push(placeholder(body).ok()?.spec);
        rest = after;
    }
    Some(nested)
}

fn unknown_type(spec: &str) -> Option<char> {
    let rest = spec
        .strip_prefix('!')
        .and_then(|rest| rest.strip_prefix(['s', 'r', 'a', 'b']))
        .unwrap_or(spec);
    let rest = after_alignment(rest);
    let rest = rest.strip_prefix(['+', '-', ' ']).unwrap_or(rest);
    let rest = rest.strip_prefix('#').unwrap_or(rest);
    let rest = rest.strip_prefix('0').unwrap_or(rest);
    let rest = after_number(rest)?;
    let rest = rest.strip_prefix(['_', ',']).unwrap_or(rest);
    let rest = after_precision(rest)?;
    let kind = rest.chars().next()?;
    (!"sbcdonNxXeEfFgG%".contains(kind)).then_some(kind)
}

fn after_alignment(text: &str) -> &str {
    let is_alignment = |character: char| matches!(character, '<' | '>' | '=' | '^');
    let mut characters = text.chars();
    let (first, second) = (characters.next(), characters.next());
    if second.is_some_and(is_alignment) {
        return characters.as_str();
    }
    if first.is_some_and(is_alignment) {
        return text.get(1..).unwrap_or_default();
    }
    text
}

fn after_number(text: &str) -> Option<&str> {
    let rest = text.trim_start_matches(|character: char| character.is_ascii_digit());
    let digits = text.strip_suffix(rest).unwrap_or_default();
    if !digits.is_empty() {
        digits.parse::<usize>().ok()?;
    }
    Some(rest)
}

fn after_precision(text: &str) -> Option<&str> {
    let Some(after) = text.strip_prefix('.') else {
        return Some(text);
    };
    let rest = after_number(after)?;
    let digits = after.strip_suffix(rest).unwrap_or_default();
    if digits.is_empty() {
        return Some(text);
    }
    digits.parse::<i32>().ok()?;
    Some(rest)
}

pub(super) fn field_name(text: &str) -> Result<FieldName<'_>, Error> {
    let (first, mut rest) = until_accessor(text);
    let argument = if first.is_empty() {
        Argument::Automatic
    } else {
        index(first).map_or(Argument::Keyword(first), Argument::Index)
    };
    let mut accessors = Vec::new();
    while !rest.is_empty() {
        let (accessor, after) = accessor(rest)?;
        accessors.push(accessor);
        rest = after;
    }
    Ok(FieldName {
        argument,
        accessors,
    })
}

fn until_accessor(text: &str) -> (&str, &str) {
    text.split_at(text.find(['.', '[']).unwrap_or(text.len()))
}

fn accessor(text: &str) -> Result<(Accessor<'_>, &str), Error> {
    if let Some(after) = text.strip_prefix('.') {
        let (name, rest) = until_accessor(after);
        if name.is_empty() {
            return Err(Error::EmptyAttribute);
        }
        return Ok((Accessor::Attribute(name), rest));
    }
    let Some(after) = text.strip_prefix('[') else {
        return Err(Error::InvalidCharacterAfterRightBracket);
    };
    let (key, rest) = after.split_once(']').ok_or(Error::MissingRightBracket)?;
    if key.is_empty() {
        return Err(Error::EmptyAttribute);
    }
    Ok((index(key).map_or(Accessor::Key(key), Accessor::Index), rest))
}

fn index(text: &str) -> Option<usize> {
    if !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::{
        Accessor, Argument, Error, Field, Part, field_name, parse, summary, unknown_types,
    };

    fn field(name: &'static str, conversion: Option<char>, spec: &'static str) -> Part<'static> {
        Part::Field(Field {
            name,
            conversion,
            spec,
        })
    }

    #[test]
    fn literals_and_fields() {
        let parts = parse("a{{b}}{0!r:>{w}}c").unwrap();
        assert_eq!(
            parts,
            [
                Part::Literal("a{b}".into()),
                field("0", Some('r'), ">{w}"),
                Part::Literal("c".into()),
            ]
        );
    }

    #[test]
    fn a_named_character_is_literal_text() {
        let parts = parse(r"\N{BULLET} {}").unwrap();
        assert_eq!(
            parts,
            [Part::Literal(r"\N{BULLET} ".into()), field("", None, "")]
        );
        let parts = parse(r"\\N{x}").unwrap();
        assert_eq!(parts, [Part::Literal(r"\\N".into()), field("x", None, "")]);
    }

    #[test]
    fn broken_strings_are_refused() {
        for (text, error) in [
            ("{", Error::UnmatchedBracket),
            ("a}", Error::MissingStartBracket),
            ("{:{:{}}}", Error::RecursionExceeded),
            ("{a!rs}", Error::UnknownConversion),
            ("{a!}", Error::UnknownConversion),
        ] {
            assert_eq!(parse(text), Err(error), "{text}");
        }
    }

    #[test]
    fn field_names_split_into_accessors() {
        let name = field_name("a.b[0][c]").unwrap();
        assert_eq!(name.argument, Argument::Keyword("a"));
        assert_eq!(
            name.accessors,
            [
                Accessor::Attribute("b"),
                Accessor::Index(0),
                Accessor::Key("c")
            ]
        );
        assert_eq!(field_name("+1").unwrap().argument, Argument::Keyword("+1"));
        for (text, error) in [
            ("a.", Error::EmptyAttribute),
            ("a[]", Error::EmptyAttribute),
            ("a[0", Error::MissingRightBracket),
            ("a[0]b", Error::InvalidCharacterAfterRightBracket),
        ] {
            assert_eq!(field_name(text), Err(error), "{text}");
        }
    }

    #[test]
    fn format_specs_name_unknown_types() {
        for (spec, expected) in [
            ("", vec![]),
            (">10s", vec![]),
            ("*^+#012,.3f", vec![]),
            ("y", vec!['y']),
            ("10.3y", vec!['y']),
            ("{<y", vec![]),
            (".y", vec!['.']),
            ("yy", vec!['y']),
            ("!ry", vec!['y']),
            ("99999999999999999999999y", vec![]),
            (".9999999999y", vec![]),
            ("{a:y}>{b:z}", vec!['y', 'z']),
            ("{a}y", vec![]),
            ("{a:{b}}", vec![]),
        ] {
            assert_eq!(unknown_types(spec), expected, "{spec}");
        }
    }

    #[test]
    fn a_summary_counts_nested_fields() {
        let found = summary("{}{2}{name:{}{3}{width}}").unwrap();
        assert_eq!(found.automatic, 2);
        assert_eq!(found.indices, [2, 3]);
        assert_eq!(found.keywords, ["name", "width"]);
        assert!(found.nested);
        assert_eq!(summary("{a:{b..}}"), Err(Error::EmptyAttribute));
    }
}
