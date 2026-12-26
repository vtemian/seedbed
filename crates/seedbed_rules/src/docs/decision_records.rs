use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use seedbed_python_ast::Position;

use super::markdown::{Line, lines};
use super::{WHOLE_FILE, files_within, is_child_of, name_of, text_of};
use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

const DECISIONS: &str = "docs/decisions";
const PLANS: &str = "docs/plans";
const SECTIONS: [&str; 4] = [
    "## Context",
    "## Decision",
    "## Consequences",
    "## Enforced by",
];
const UNLINKED: &str = "plan links no decision (docs/decisions/NNNN-<slug>.md)";
const FILE_START: Position = Position { line: 1, column: 1 };

pub(crate) const DECISION_RECORDS: Rule = Rule {
    name: "decision-records",
    summary: "a decision record or a plan does not follow the decision convention",
    advice: "follow docs/decisions/README.md",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

struct Plan {
    path: String,
    date: String,
    links: BTreeMap<(usize, String), usize>,
}

impl Plan {
    fn linked(&self) -> impl Iterator<Item = &str> {
        self.links.keys().map(|(_, name)| name.as_str())
    }
}

fn check(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    if !context.root.join(DECISIONS).is_dir() {
        return;
    }
    let records: Vec<String> = markdown_in(context, found, DECISIONS)
        .into_iter()
        .filter(|path| name_of(path) != "README.md")
        .collect();
    for path in &records {
        check_record(context, found, path);
    }
    check_numbers(found, &records);
    check_plans(context, found);
}

fn markdown_in(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
    folder: &str,
) -> Vec<String> {
    files_within(context, found, folder)
        .into_iter()
        .filter(|path| is_child_of(path, folder) && is_markdown(path))
        .collect()
}

fn is_markdown(path: &str) -> bool {
    Path::new(path)
        .extension()
        .is_some_and(|extension| extension == "md")
}

fn check_record(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics, path: &str) {
    let Some(text) = text_of(context, found, path) else {
        return;
    };
    let lines = lines(&text);
    let sections: Vec<&str> = lines
        .iter()
        .filter(|line| !line.fenced && line.text.starts_with("## "))
        .map(|line| line.text.trim_end())
        .collect();
    if sections != SECTIONS {
        let wanted = SECTIONS.join(", ");
        let shown: Vec<String> = sections.iter().map(|line| format!("'{line}'")).collect();
        let shown = shown.join(", ");
        let message = format!("headings must be exactly {wanted}; found [{shown}]");
        found.push_path(path, FILE_START, message);
    } else if !lines.first().is_some_and(is_title) {
        let message = "first line must be '# NNNN. Title'".to_owned();
        found.push_path(path, FILE_START, message);
    }
}

fn is_title(line: &Line<'_>) -> bool {
    let Some(rest) = line.text.strip_prefix("# ") else {
        return false;
    };
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    digits.len() == 4
        && rest
            .strip_prefix(&digits)
            .is_some_and(|title| title.starts_with(". "))
}

fn number_of(name: &str) -> Option<u32> {
    let (number, slug) = name.strip_suffix(".md")?.split_once('-')?;
    let numbered = number.len() == 4 && number.bytes().all(|byte| byte.is_ascii_digit());
    let named = !slug.is_empty()
        && slug
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-');
    if !numbered || !named {
        return None;
    }
    number.parse().ok()
}

fn check_numbers(found: &mut ProjectDiagnostics, records: &[String]) {
    let mut used: BTreeMap<u32, usize> = BTreeMap::new();
    for number in records.iter().filter_map(|path| number_of(name_of(path))) {
        *used.entry(number).or_default() += 1;
    }
    if used.contains_key(&0) {
        let message = "number 0000 is used; numbers start at 0001".to_owned();
        found.push_path(DECISIONS, WHOLE_FILE, message);
    }
    let last = used.keys().next_back().copied().unwrap_or_default();
    for number in 1..=last {
        let fault = match used.get(&number) {
            None => "is missing",
            Some(1) => continue,
            Some(_) => "is used twice",
        };
        let message = format!("number {number:04} {fault}");
        found.push_path(DECISIONS, WHOLE_FILE, message);
    }
}

fn check_plans(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let mut plans = Vec::new();
    for path in markdown_in(context, found, PLANS) {
        let Some(date) = date_of(name_of(&path)) else {
            continue;
        };
        let Some(text) = text_of(context, found, &path) else {
            continue;
        };
        let links = links_of(&text);
        plans.push(Plan { path, date, links });
    }
    let folder = context.root.join(DECISIONS);
    let linked: BTreeSet<&str> = plans.iter().flat_map(Plan::linked).collect();
    let dead: BTreeSet<&str> = linked
        .into_iter()
        .filter(|name| !folder.join(name).is_file())
        .collect();
    for plan in &plans {
        check_links(&dead, found, plan);
    }
    let first = plans
        .iter()
        .filter(|plan| plan.linked().any(|name| !dead.contains(name)))
        .map(|plan| plan.date.as_str())
        .min();
    let Some(first) = first else {
        return;
    };
    let unlinked = plans
        .iter()
        .filter(|plan| plan.date.as_str() >= first && plan.links.is_empty());
    for plan in unlinked {
        found.push_path(&plan.path, FILE_START, UNLINKED.to_owned());
    }
}

fn check_links(dead: &BTreeSet<&str>, found: &mut ProjectDiagnostics, plan: &Plan) {
    let links = plan.links.iter();
    for ((line, name), column) in links.filter(|((_, name), _)| dead.contains(name.as_str())) {
        let position = Position {
            line: *line,
            column: *column,
        };
        let message = format!("plan links {DECISIONS}/{name}, which does not exist");
        found.push_path(&plan.path, position, message);
    }
}

fn date_of(name: &str) -> Option<String> {
    let date = name.get(..10)?;
    let shaped = date.bytes().enumerate().all(|(at, byte)| match at {
        4 | 7 => byte == b'-',
        _ => byte.is_ascii_digit(),
    });
    (shaped && name.get(10..)?.starts_with('-')).then(|| date.to_owned())
}

fn links_of(text: &str) -> BTreeMap<(usize, String), usize> {
    let mut links = BTreeMap::new();
    for line in lines(text)
        .into_iter()
        .filter(|line| !line.fenced && line.text.contains('/'))
    {
        let mentioned = mentions(&line);
        let linked = line.links();
        let relative = linked
            .iter()
            .filter_map(|link| Some((resolved(link.text)?, link.column)));
        for (name, column) in mentioned.into_iter().chain(relative) {
            links.entry((line.number, name)).or_insert(column);
        }
    }
    links
}

fn mentions(line: &Line<'_>) -> Vec<(String, usize)> {
    let prefix = format!("{DECISIONS}/");
    let found = line.text.match_indices(&prefix);
    found
        .filter_map(|(at, _)| {
            let rest = line.text.get(at + prefix.len()..)?;
            let end = rest
                .find(|found: char| !(found.is_ascii_alphanumeric() || matches!(found, '-' | '.')))
                .unwrap_or(rest.len());
            let name = record_name(rest.get(..end)?)?;
            Some((name.to_owned(), line.column_of(at)))
        })
        .collect()
}

fn record_name(text: &str) -> Option<&str> {
    let end = text.find(".md")? + ".md".len();
    let name = text.get(..end)?;
    number_of(name).map(|_| name)
}

fn resolved(target: &str) -> Option<String> {
    let target = target.split_once('#').map_or(target, |(path, _)| path);
    let mut folders: Vec<&str> = PLANS.split('/').collect();
    for part in target.split('/') {
        match part {
            "." => {}
            ".." => {
                folders.pop()?;
            }
            other => folders.push(other),
        }
    }
    let name = folders.pop()?;
    let inside = folders.join("/") == DECISIONS;
    (inside && number_of(name).is_some()).then(|| name.to_owned())
}
