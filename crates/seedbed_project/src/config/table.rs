use toml::Spanned;
use toml::de::{DeTable, DeValue};

use crate::error::ProjectError;

const STRINGS: &str = "an array of strings";
const TABLES: &str = "an array of tables";

pub(super) struct Entry<'doc> {
    pub(super) key: &'doc str,
    at: usize,
    value: &'doc DeValue<'doc>,
}

pub(super) struct Table<'doc> {
    pub(super) name: String,
    at: usize,
    text: &'doc str,
    values: &'doc DeTable<'doc>,
}

pub(super) fn line_of(text: &str, offset: usize) -> usize {
    text.bytes()
        .take(offset)
        .filter(|byte| *byte == b'\n')
        .count()
        + 1
}

impl<'doc> Table<'doc> {
    pub(super) const fn document(text: &'doc str, values: &'doc DeTable<'doc>) -> Self {
        Self {
            name: String::new(),
            at: 0,
            text,
            values,
        }
    }

    pub(super) fn entries(&self) -> impl Iterator<Item = Entry<'doc>> {
        self.values.iter().map(|(key, value)| Entry {
            key: key.get_ref(),
            at: key.span().start,
            value: value.get_ref(),
        })
    }

    fn entry(&self, key: &str) -> Option<Entry<'doc>> {
        self.entries().find(|entry| entry.key == key)
    }

    pub(super) fn allow_only(&self, known: &[&str]) -> Result<(), ProjectError> {
        match self.entries().find(|entry| !known.contains(&entry.key)) {
            Some(entry) => Err(ProjectError::UnknownKey {
                line: line_of(self.text, entry.at),
                table: self.name.clone(),
                key: entry.key.to_owned(),
            }),
            None => Ok(()),
        }
    }

    fn wrong_type(
        &self,
        entry: &Entry<'_>,
        expected: &'static str,
        found: &DeValue<'_>,
    ) -> ProjectError {
        ProjectError::WrongType {
            line: line_of(self.text, entry.at),
            table: self.name.clone(),
            key: entry.key.to_owned(),
            expected,
            found: found.type_str(),
        }
    }

    pub(super) fn invalid(&self, key: &str, value: &str, reason: &'static str) -> ProjectError {
        ProjectError::InvalidValue {
            line: line_of(self.text, self.entry(key).map_or(self.at, |entry| entry.at)),
            table: self.name.clone(),
            key: key.to_owned(),
            value: value.to_owned(),
            reason,
        }
    }

    pub(super) fn required<T>(
        &self,
        key: &'static str,
        value: Option<T>,
    ) -> Result<T, ProjectError> {
        value.ok_or_else(|| ProjectError::MissingKey {
            line: line_of(self.text, self.at),
            table: self.name.clone(),
            key,
        })
    }

    pub(super) fn text_of(&self, entry: &Entry<'_>) -> Result<String, ProjectError> {
        match entry.value.as_str() {
            Some(value) => Ok(value.to_owned()),
            None => Err(self.wrong_type(entry, "a string", entry.value)),
        }
    }

    pub(super) fn string(&self, key: &str) -> Result<Option<String>, ProjectError> {
        self.entry(key)
            .map(|entry| self.text_of(&entry))
            .transpose()
    }

    pub(super) fn text(&self, key: &'static str) -> Result<String, ProjectError> {
        let value = self.required(key, self.string(key)?)?;
        if value.is_empty() {
            return Err(self.invalid(key, &value, "is empty"));
        }
        Ok(value)
    }

    pub(super) fn filled(&self, key: &'static str) -> Result<Vec<String>, ProjectError> {
        let values = self.required(key, self.strings(key)?)?;
        if values.is_empty() {
            return Err(self.invalid(key, "[]", "is empty"));
        }
        if values.iter().any(String::is_empty) {
            return Err(self.invalid(key, "", "is empty"));
        }
        Ok(values)
    }

    pub(super) fn boolean(&self, key: &str) -> Result<Option<bool>, ProjectError> {
        let Some(entry) = self.entry(key) else {
            return Ok(None);
        };
        match entry.value.as_bool() {
            Some(value) => Ok(Some(value)),
            None => Err(self.wrong_type(&entry, "a boolean", entry.value)),
        }
    }

    pub(super) fn strings(&self, key: &str) -> Result<Option<Vec<String>>, ProjectError> {
        let Some(entry) = self.entry(key) else {
            return Ok(None);
        };
        let Some(items) = entry.value.as_array() else {
            return Err(self.wrong_type(&entry, STRINGS, entry.value));
        };
        items
            .iter()
            .map(|item| match item.get_ref().as_str() {
                Some(value) => Ok(value.to_owned()),
                None => Err(self.wrong_type(&entry, STRINGS, item.get_ref())),
            })
            .collect::<Result<_, _>>()
            .map(Some)
    }

    pub(super) fn table_of(&self, entry: &Entry<'doc>) -> Result<Self, ProjectError> {
        match entry.value.as_table() {
            Some(values) => Ok(self.child(entry, entry.at, values)),
            None => Err(self.wrong_type(entry, "a table", entry.value)),
        }
    }

    pub(super) fn table(&self, key: &str) -> Result<Option<Self>, ProjectError> {
        self.entry(key)
            .map(|entry| self.table_of(&entry))
            .transpose()
    }

    pub(super) fn tables(&self, key: &str) -> Result<Vec<Self>, ProjectError> {
        let Some(entry) = self.entry(key) else {
            return Ok(Vec::new());
        };
        let Some(items) = entry.value.as_array() else {
            return Err(self.wrong_type(&entry, TABLES, entry.value));
        };
        items
            .iter()
            .map(|item| self.element(&entry, item))
            .collect()
    }

    fn element(
        &self,
        entry: &Entry<'doc>,
        item: &'doc Spanned<DeValue<'doc>>,
    ) -> Result<Self, ProjectError> {
        match item.get_ref().as_table() {
            Some(values) => Ok(self.child(entry, item.span().start, values)),
            None => Err(self.wrong_type(entry, TABLES, item.get_ref())),
        }
    }

    fn child(&self, entry: &Entry<'doc>, at: usize, values: &'doc DeTable<'doc>) -> Self {
        let name = if self.name.is_empty() {
            entry.key.to_owned()
        } else {
            format!("{}.{}", self.name, entry.key)
        };
        Self {
            name,
            at,
            text: self.text,
            values,
        }
    }
}
