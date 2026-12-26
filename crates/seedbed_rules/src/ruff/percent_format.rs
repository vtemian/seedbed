use std::borrow::Cow;
use std::collections::BTreeSet;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Error {
    UnmatchedKeyParentheses,
    UnsupportedCharacter(char),
    Incomplete,
    TooBig,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Quantity {
    Amount(i32),
    FromValues,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Precision {
    Dot,
    Of(Quantity),
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Spec<'text> {
    pub(super) key: Option<&'text str>,
    pub(super) flags: &'text str,
    pub(super) width: Option<Quantity>,
    pub(super) precision: Option<Precision>,
    pub(super) conversion: char,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Part<'text> {
    Literal(Cow<'text, str>),
    Spec(Spec<'text>),
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Summary<'text> {
    pub(super) positional: usize,
    pub(super) keys: BTreeSet<&'text str>,
    pub(super) starred: bool,
}

pub(super) fn summary(text: &str) -> Result<Summary<'_>, Error> {
    let mut summary = Summary {
        positional: 0,
        keys: BTreeSet::new(),
        starred: false,
    };
    for part in parse(text)? {
        let Part::Spec(spec) = part else {
            continue;
        };
        match spec.key {
            Some(key) => {
                summary.keys.insert(key);
            }
            None => summary.positional += 1,
        }
        let precision = Some(Precision::Of(Quantity::FromValues));
        let stars = [
            spec.width == Some(Quantity::FromValues),
            spec.precision == precision,
        ];
        for _ in stars.iter().filter(|star| **star) {
            summary.positional += 1;
            summary.starred = true;
        }
    }
    Ok(summary)
}

pub(super) fn parse(text: &str) -> Result<Vec<Part<'_>>, Error> {
    let mut parts = Vec::new();
    let mut literal = Cow::Borrowed("");
    let mut rest = text;
    while let Some(at) = rest.find('%') {
        let (before, percent) = rest.split_at(at);
        append(&mut literal, before);
        let after = percent.strip_prefix('%').unwrap_or_default();
        if let Some(after) = after.strip_prefix('%') {
            append(&mut literal, "%");
            rest = after;
            continue;
        }
        if after.is_empty() {
            return Err(Error::Incomplete);
        }
        if !literal.is_empty() {
            parts.push(Part::Literal(std::mem::take(&mut literal)));
        }
        let (spec, after) = specifier(after)?;
        parts.push(Part::Spec(spec));
        rest = after;
    }
    append(&mut literal, rest);
    if !literal.is_empty() {
        parts.push(Part::Literal(literal));
    }
    Ok(parts)
}

fn append<'text>(literal: &mut Cow<'text, str>, text: &'text str) {
    if literal.is_empty() {
        *literal = Cow::Borrowed(text);
    } else if !text.is_empty() {
        literal.to_mut().push_str(text);
    }
}

fn specifier(text: &str) -> Result<(Spec<'_>, &str), Error> {
    let (key, rest) = mapping_key(text)?;
    let after_flags = rest.trim_start_matches(['#', '0', '-', ' ', '+']);
    let flags = rest.strip_suffix(after_flags).unwrap_or_default();
    let (width, rest) = quantity(after_flags)?;
    let (precision, rest) = precision(rest)?;
    let rest = rest.strip_prefix(['h', 'l', 'L']).unwrap_or(rest);
    let mut characters = rest.chars();
    let conversion = characters.next().ok_or(Error::Incomplete)?;
    if !"diouxXeEfFgGcrsa".contains(conversion) {
        return Err(Error::UnsupportedCharacter(conversion));
    }
    let spec = Spec {
        key,
        flags,
        width,
        precision,
        conversion,
    };
    Ok((spec, characters.as_str()))
}

fn mapping_key(text: &str) -> Result<(Option<&str>, &str), Error> {
    let Some(inside) = text.strip_prefix('(') else {
        return Ok((None, text));
    };
    let mut open = 1_usize;
    for (at, character) in inside.char_indices() {
        if character == '(' {
            open += 1;
        } else if character == ')' {
            open -= 1;
        }
        if open == 0 {
            let (key, rest) = inside.split_at(at);
            return Ok((Some(key), rest.strip_prefix(')').unwrap_or_default()));
        }
    }
    Err(Error::UnmatchedKeyParentheses)
}

fn quantity(text: &str) -> Result<(Option<Quantity>, &str), Error> {
    if let Some(rest) = text.strip_prefix('*') {
        return Ok((Some(Quantity::FromValues), rest));
    }
    let rest = text.trim_start_matches(|character: char| character.is_ascii_digit());
    let digits = text.strip_suffix(rest).unwrap_or_default();
    if digits.is_empty() {
        return Ok((None, text));
    }
    match digits.parse() {
        Ok(amount) => Ok((Some(Quantity::Amount(amount)), rest)),
        Err(_) => Err(Error::TooBig),
    }
}

fn precision(text: &str) -> Result<(Option<Precision>, &str), Error> {
    let Some(after) = text.strip_prefix('.') else {
        return Ok((None, text));
    };
    let (found, rest) = quantity(after)?;
    let precision = found.map_or(Precision::Dot, Precision::Of);
    Ok((Some(precision), rest))
}

#[cfg(test)]
mod tests {
    use super::{Error, Part, Precision, Quantity, Spec, parse, summary};

    fn plain(conversion: char) -> Part<'static> {
        Part::Spec(Spec {
            key: None,
            flags: "",
            width: None,
            precision: None,
            conversion,
        })
    }

    #[test]
    fn literals_join_around_doubled_percent_signs() {
        let parts = parse("a%%b%sc").unwrap();
        assert_eq!(
            parts,
            [
                Part::Literal("a%b".into()),
                plain('s'),
                Part::Literal("c".into())
            ]
        );
    }

    #[test]
    fn a_specifier_has_every_field() {
        let parts = parse("%(a(b)c)-#0*.12ld").unwrap();
        let spec = Spec {
            key: Some("a(b)c"),
            flags: "-#0",
            width: Some(Quantity::FromValues),
            precision: Some(Precision::Of(Quantity::Amount(12))),
            conversion: 'd',
        };
        assert_eq!(parts, [Part::Spec(spec)]);
    }

    #[test]
    fn broken_strings_are_refused() {
        for (text, error) in [
            ("%", Error::Incomplete),
            ("%5", Error::Incomplete),
            ("%(a)", Error::Incomplete),
            ("%(a", Error::UnmatchedKeyParentheses),
            ("%b", Error::UnsupportedCharacter('b')),
            ("% %", Error::UnsupportedCharacter('%')),
            ("%lld", Error::UnsupportedCharacter('l')),
            ("%99999999999d", Error::TooBig),
        ] {
            assert_eq!(parse(text), Err(error), "{text}");
        }
    }

    #[test]
    fn stars_count_as_positional_arguments() {
        let found = summary("%(a)s %(a)s %*.*d %.s").unwrap();
        assert_eq!(found.positional, 4);
        assert_eq!(found.keys.into_iter().collect::<Vec<_>>(), ["a"]);
        assert!(found.starred);
    }
}
