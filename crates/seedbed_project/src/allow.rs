use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::config::Config;
use crate::error::ProjectError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllowEntry<'config> {
    pub rule: &'config str,
    pub key: &'config str,
}

impl AllowEntry<'_> {
    #[must_use]
    pub fn is_about(&self, path: &str) -> bool {
        self.key
            .strip_prefix(path)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
    }
}

pub struct Allowances<'config> {
    tables: &'config BTreeMap<String, BTreeMap<String, String>>,
    used: BTreeSet<(&'config str, &'config str)>,
}

impl<'config> Allowances<'config> {
    pub fn new(config: &'config Config, rules: &[&str]) -> Result<Self, ProjectError> {
        match config
            .allow
            .keys()
            .find(|rule| !rules.contains(&rule.as_str()))
        {
            Some(rule) => Err(ProjectError::UnknownRule { rule: rule.clone() }),
            None => Ok(Self {
                tables: &config.allow,
                used: BTreeSet::new(),
            }),
        }
    }

    pub fn excuses(&mut self, rule: &str, path: &str, subject: Option<&str>) -> bool {
        let Some((rule, entries)) = self.tables.get_key_value(rule) else {
            return false;
        };
        let wanted = subject.map_or(Cow::Borrowed(path), |subject| {
            Cow::Owned(format!("{path}::{subject}"))
        });
        let Some((key, _)) = entries.get_key_value(wanted.as_ref()) else {
            return false;
        };
        self.used.insert((rule, key));
        true
    }

    pub fn unused(&self) -> impl Iterator<Item = AllowEntry<'config>> + '_ {
        self.entries()
            .filter(|(entry, _)| !self.used.contains(&(entry.rule, entry.key)))
            .map(|(entry, _)| entry)
    }

    pub fn without_reason(&self) -> impl Iterator<Item = AllowEntry<'config>> + '_ {
        self.entries()
            .filter(|(_, reason)| reason.trim().is_empty())
            .map(|(entry, _)| entry)
    }

    fn entries(&self) -> impl Iterator<Item = (AllowEntry<'config>, &'config str)> + use<'config> {
        self.tables.iter().flat_map(|(rule, entries)| {
            entries
                .iter()
                .map(move |(key, reason)| (AllowEntry { rule, key }, reason.as_str()))
        })
    }
}
