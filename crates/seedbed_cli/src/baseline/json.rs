use std::collections::BTreeMap;
use std::str::Chars;

use crate::output::quoted;

use super::Counts;

struct Reader<'text> {
    text: &'text str,
    rest: Chars<'text>,
}

pub(super) fn read(text: &str) -> Result<BTreeMap<String, Counts>, String> {
    let mut reader = Reader {
        text,
        rest: text.chars(),
    };
    let rules = reader.object(counts)?;
    match reader.next_token() {
        None => Ok(rules),
        Some(_) => Err(reader.wrong("something follows the closing `}`")),
    }
}

fn counts(reader: &mut Reader<'_>) -> Result<Counts, String> {
    reader.object(Reader::count)
}

impl Reader<'_> {
    fn wrong(&self, reason: &str) -> String {
        let read = self.text.len() - self.rest.as_str().len();
        let line = self.text.bytes().take(read).filter(|b| *b == b'\n').count() + 1;
        format!("malformed at line {line}: {reason}")
    }

    fn next_token(&mut self) -> Option<char> {
        self.rest
            .by_ref()
            .find(|next| !matches!(next, ' ' | '\t' | '\r' | '\n'))
    }

    fn peek_token(&self) -> Option<char> {
        self.rest
            .clone()
            .find(|next| !matches!(next, ' ' | '\t' | '\r' | '\n'))
    }

    fn expect(&mut self, wanted: char) -> Result<(), String> {
        if self.next_token() == Some(wanted) {
            return Ok(());
        }
        Err(self.wrong(&format!("expected `{wanted}`")))
    }

    fn object<T, F: Fn(&mut Self) -> Result<T, String>>(
        &mut self,
        value: F,
    ) -> Result<BTreeMap<String, T>, String> {
        self.expect('{')?;
        let mut entries = BTreeMap::new();
        if self.peek_token() == Some('}') {
            self.expect('}')?;
            return Ok(entries);
        }
        loop {
            let key = self.string()?;
            self.expect(':')?;
            let found = value(self)?;
            if entries.insert(key, found).is_some() {
                return Err(self.wrong("a key is repeated"));
            }
            match self.next_token() {
                Some(',') => {}
                Some('}') => return Ok(entries),
                Some(_) | None => return Err(self.wrong("expected `,` or `}`")),
            }
        }
    }

    fn count(&mut self) -> Result<u64, String> {
        let from = self.peek_token().filter(char::is_ascii_digit);
        let Some(first) = from.and_then(|_| self.next_token()) else {
            return Err(self.wrong("expected a count"));
        };
        let mut digits = String::from(first);
        while let Some(digit) = self.rest.clone().next().filter(char::is_ascii_digit) {
            digits.push(digit);
            self.rest.next();
        }
        if first == '0' && digits.len() > 1 {
            return Err(self.wrong("a count has a leading zero"));
        }
        digits
            .parse()
            .map_err(|error| self.wrong(&format!("a count is out of range: {error}")))
    }

    fn string(&mut self) -> Result<String, String> {
        self.expect('"')?;
        let mut text = String::new();
        loop {
            match self.rest.next() {
                Some('"') => return Ok(text),
                Some('\\') => text.push(self.escape()?),
                Some(control) if control < ' ' => {
                    return Err(self.wrong("a control character in a string"));
                }
                Some(other) => text.push(other),
                None => return Err(self.wrong("a string is not closed")),
            }
        }
    }

    fn escape(&mut self) -> Result<char, String> {
        match self.rest.next() {
            Some(same @ ('"' | '\\' | '/')) => Ok(same),
            Some('b') => Ok('\u{8}'),
            Some('f') => Ok('\u{c}'),
            Some('n') => Ok('\n'),
            Some('r') => Ok('\r'),
            Some('t') => Ok('\t'),
            Some('u') => self.unicode(),
            Some(_) | None => Err(self.wrong("an unknown escape")),
        }
    }

    fn unicode(&mut self) -> Result<char, String> {
        let mut units = vec![self.unit()?];
        if (0xD800..0xDC00).contains(&units[0]) {
            if (self.rest.next(), self.rest.next()) != (Some('\\'), Some('u')) {
                return Err(self.wrong("half of a surrogate pair"));
            }
            units.push(self.unit()?);
        }
        match char::decode_utf16(units).next() {
            Some(Ok(character)) => Ok(character),
            Some(Err(_)) | None => Err(self.wrong("half of a surrogate pair")),
        }
    }

    fn unit(&mut self) -> Result<u16, String> {
        let mut unit = 0;
        for _ in 0..4 {
            let digit = self.rest.next().and_then(|next| next.to_digit(16));
            let digit = digit.and_then(|digit| u16::try_from(digit).ok());
            let Some(digit) = digit else {
                return Err(self.wrong("`\\u` takes four hexadecimal digits"));
            };
            unit = unit * 16 + digit;
        }
        Ok(unit)
    }
}

pub(super) fn written(rules: &BTreeMap<String, Counts>) -> String {
    let rules = rules.iter().map(|(rule, counts)| {
        let counts = counts
            .iter()
            .map(|(key, count)| format!("  {}: {count}", quoted(key)));
        format!(
            " {}: {}",
            quoted(rule),
            braced(&counts.collect::<Vec<_>>(), " ")
        )
    });
    let mut text = braced(&rules.collect::<Vec<_>>(), "");
    text.push('\n');
    text
}

fn braced(entries: &[String], indent: &str) -> String {
    if entries.is_empty() {
        return "{}".to_owned();
    }
    format!("{{\n{}\n{indent}}}", entries.join(",\n"))
}
