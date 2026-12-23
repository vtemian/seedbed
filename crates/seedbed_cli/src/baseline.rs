use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::Path;
use std::process;

use seedbed_rules::{Check, Diagnostic, Report, Rule};

use crate::failure::Failure;
use crate::project::Analysis;

mod json;

const FOLDER: &str = "seedbed";
const FILE: &str = "baseline.json";

type Counts = BTreeMap<String, u64>;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Baseline {
    rules: BTreeMap<String, Counts>,
}

pub(crate) struct Found {
    rules: BTreeMap<&'static str, Counts>,
}

fn key(report: &Report, found: &Diagnostic) -> String {
    format!("{}::{}", report.path(found.path), found.message)
}

impl Found {
    pub(crate) fn of(analysis: &Analysis) -> Self {
        let report = &analysis.report;
        let mut rules: BTreeMap<&'static str, Counts> = BTreeMap::new();
        let recordable = report
            .diagnostics
            .iter()
            .filter(|found| analysis.records(found));
        for found in recordable {
            let counts = rules.entry(found.rule).or_default();
            *counts.entry(key(report, found)).or_default() += 1;
        }
        Self { rules }
    }

    pub(crate) fn count(&self, report: &Report, found: &Diagnostic) -> u64 {
        count_in(&self.rules, found.rule, &key(report, found))
    }
}

fn count_in<K: Ord + std::borrow::Borrow<str>>(
    rules: &BTreeMap<K, Counts>,
    rule: &str,
    key: &str,
) -> u64 {
    rules
        .get(rule)
        .and_then(|counts| counts.get(key))
        .copied()
        .unwrap_or(0)
}

fn unseen<'run>(analysis: &'run Analysis, rule: &str) -> impl Fn(&str) -> bool + use<'run> {
    let rule = analysis.rules.iter().find(|known| known.name == rule);
    let looked_at = analysis.looked_at();
    let refused = analysis.refused();
    move |key: &str| match rule.map(|rule| rule.check) {
        None => true,
        Some(Check::Project(_)) => analysis.partial || !refused.is_empty(),
        Some(Check::File(_) | Check::Refused(_)) => match analysis.path_of(key) {
            Some(path) => analysis.partial && !looked_at.contains(path) || refused.contains(path),
            None => analysis.partial && !analysis.removed(key),
        },
    }
}

impl Baseline {
    pub(crate) fn has(&self, rule: &str) -> bool {
        self.rules.contains_key(rule)
    }

    pub(crate) fn allows(&self, report: &Report, found: &Diagnostic) -> u64 {
        count_in(&self.rules, found.rule, &key(report, found))
    }

    pub(crate) fn sum(&self, rule: &str) -> u64 {
        self.rules
            .get(rule)
            .map_or(0, |counts| summed(counts.values()))
    }

    pub(crate) fn total(&self, rules: &[&Rule]) -> u64 {
        rules
            .iter()
            .fold(0, |total, rule| total.saturating_add(self.sum(rule.name)))
    }

    pub(crate) fn unknown(&self, rules: &[&Rule]) -> Vec<&str> {
        self.rules
            .keys()
            .map(String::as_str)
            .filter(|name| rules.iter().all(|rule| rule.name != *name))
            .collect()
    }

    pub(crate) fn lowered(&self, found: &Found, analysis: &Analysis) -> Self {
        let rules = self.rules.iter().map(|(rule, counts)| {
            let unseen = unseen(analysis, rule);
            let kept = counts.iter().filter_map(|(key, count)| {
                let now = still_held(found, rule, key, unseen(key)).min(*count);
                (now > 0).then(|| (key.clone(), now))
            });
            (rule.clone(), kept.collect())
        });
        Self {
            rules: rules.collect(),
        }
    }

    pub(crate) fn record(&mut self, rule: &Rule, found: &Found, analysis: &Analysis) {
        let unseen = unseen(analysis, rule.name);
        let mut counts = found.rules.get(rule.name).cloned().unwrap_or_default();
        let held = self.rules.remove(rule.name).unwrap_or_default();
        for (key, count) in held {
            if unseen(&key) {
                counts.entry(key).or_insert(count);
            }
        }
        self.rules.insert(rule.name.to_owned(), counts);
    }

    pub(crate) fn gone(&self, lowered: &Self) -> String {
        let mut gone = String::new();
        for (rule, counts) in &self.rules {
            let changed = counts
                .iter()
                .filter(|(key, count)| count_in(&lowered.rules, rule, key) < **count);
            gone.extend(changed.map(|(key, _)| format!("    {rule}: {}\n", key.escape_debug())));
        }
        gone
    }
}

fn still_held(found: &Found, rule: &str, key: &str, unseen: bool) -> u64 {
    if unseen {
        return u64::MAX;
    }
    count_in(&found.rules, rule, key)
}

fn summed<'counts>(counts: impl Iterator<Item = &'counts u64>) -> u64 {
    counts.fold(0, |total, count| total.saturating_add(*count))
}

fn failure(reason: &str) -> Failure {
    Failure(format!("{FOLDER}/{FILE}: {reason}"))
}

pub(crate) fn read(root: &Path, rules: &[&Rule]) -> Result<Baseline, Failure> {
    let text = match fs::read_to_string(root.join(FOLDER).join(FILE)) {
        Ok(text) => text,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(Baseline::default()),
        Err(error) => return Err(failure(&error.to_string())),
    };
    let baseline = Baseline {
        rules: json::read(&text).map_err(|reason| failure(&reason))?,
    };
    let hidden = rules
        .iter()
        .find(|rule| matches!(rule.check, Check::Refused(_)) && baseline.has(rule.name));
    match hidden {
        Some(rule) => Err(failure(&format!(
            "{} cannot be recorded: remove it, and fix the file or exclude it",
            rule.name
        ))),
        None => Ok(baseline),
    }
}

pub(crate) fn write(root: &Path, baseline: &Baseline) -> Result<(), Failure> {
    let folder = root.join(FOLDER);
    let partial = folder.join(format!("{FILE}.{}.tmp", process::id()));
    let text = json::written(&baseline.rules);
    let written = fs::create_dir_all(&folder)
        .and_then(|()| fs::write(&partial, text))
        .and_then(|()| fs::rename(&partial, folder.join(FILE)));
    written.map_err(|error| {
        let left = fs::remove_file(&partial).err();
        match left {
            Some(left) if left.kind() != ErrorKind::NotFound => {
                failure(&format!("{error}; {}: {left}", partial.display()))
            }
            Some(_) | None => failure(&error.to_string()),
        }
    })
}
