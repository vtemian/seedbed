use std::collections::{BTreeMap, BTreeSet};

use crate::config::Config;
use crate::error::ProjectError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllowEntry<'config> {
    pub rule: &'config str,
    pub key: &'config str,
    pub path: &'config str,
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

    pub fn excuses(&mut self, rule: &str, path: &str, name: &str) -> bool {
        let Some((rule, entries)) = self.tables.get_key_value(rule) else {
            return false;
        };
        let Some((key, _)) = entries.get_key_value(&format!("{path}::{name}")) else {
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
            entries.iter().map(move |(key, reason)| {
                let path = key.split_once("::").map_or(key.as_str(), |(path, _)| path);
                (AllowEntry { rule, key, path }, reason.as_str())
            })
        })
    }
}
