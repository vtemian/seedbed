use std::collections::BTreeSet;
use std::env;
use std::ffi::OsString;
use std::path::Path;
use std::process::ExitCode;

use seedbed_project::{Config, ProjectError, Role, Tree, discover};
use seedbed_rules::{Report, Rule, Runner, all, unexempted};

const UNEXEMPTED: &str = "--unexempted";
const ONLY: &str = "--only";
const SYNTAX_ERROR: &str = "syntax-error";

fn listing(project: &Path) -> Result<String, ProjectError> {
    let files = discover(project, &Config::load(project)?)?;
    let files = files
        .iter()
        .map(|file| format!("file\t{}\t{}\n", file.path, role_name(file.role)));
    let rules = all().iter().map(|rule| {
        let exempt: Vec<&str> = rule.exempt_roles.iter().copied().map(role_name).collect();
        format!("rule\t{}\t{}\n", rule.name, exempt.join(","))
    });
    let unexempted = unexempted()
        .iter()
        .map(|rule| format!("unexempted\t{}\t\n", rule.name));
    Ok(files.chain(rules).chain(unexempted).collect())
}

fn run_readable(project: &Path, rules: &[&'static Rule]) -> Result<Vec<Report>, ProjectError> {
    let mut config = Config::load(project)?;
    config.allow.clear();
    let tree = Tree::new(project, &config)?;
    let files = tree.sources(&config)?;
    let runner = Runner {
        root: project,
        config: &config,
        rules,
    };
    let first = runner.run(files, &tree)?;
    if first.refused.is_empty() {
        return Ok(vec![first]);
    }
    let refused: BTreeSet<&str> = first.refused.iter().map(|id| first.path(*id)).collect();
    let readable = first.files.iter();
    let readable = readable.filter(|file| !refused.contains(file.path.as_str()));
    let second = runner.run(readable.cloned().collect(), &tree)?;
    Ok(vec![second, first])
}

fn found_without_exemptions(project: &Path) -> Result<String, ProjectError> {
    let reports = run_readable(project, unexempted())?;
    let Some(report) = reports.first() else {
        return Ok(String::new());
    };
    let found = report.diagnostics.iter().map(|found| {
        let path = report.path(found.path);
        let line = found.position.line;
        format!("{}\t{path}\t{line}\t{}\n", found.rule, found.message)
    });
    Ok(found.collect())
}

fn found_by(project: &Path, names: &str) -> Result<String, ProjectError> {
    let wanted: BTreeSet<&str> = names.split(',').chain([SYNTAX_ERROR]).collect();
    let rules: Vec<&'static Rule> = all()
        .iter()
        .filter(|rule| wanted.contains(rule.name))
        .copied()
        .collect();
    let reports = run_readable(project, &rules)?;
    let mut rows = Vec::new();
    for (at, report) in reports.iter().enumerate() {
        let refusals = at + 1 == reports.len();
        for found in &report.diagnostics {
            let is_refusal = found.rule == SYNTAX_ERROR;
            if (is_refusal && !refusals) || (!is_refusal && at > 0) {
                continue;
            }
            let path = report.path(found.path);
            let place = found.position;
            rows.push(format!(
                "{}\t{path}\t{}\t{}\t{}\n",
                found.rule, place.line, place.column, found.message
            ));
        }
    }
    Ok(rows.concat())
}

fn role_name(role: Role) -> &'static str {
    match role {
        Role::Production => "production",
        Role::Test => "test",
        Role::Script => "script",
        Role::Migration => "migration",
    }
}

#[expect(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "this example exists to print the files of a project, the roles each rule skips and what rules find"
)]
fn main() -> ExitCode {
    let arguments: Vec<OsString> = env::args_os().skip(1).collect();
    let printed = match arguments.as_slice() {
        [project] => listing(Path::new(project)),
        [project, mode] if mode == UNEXEMPTED => found_without_exemptions(Path::new(project)),
        [project, mode, names] if mode == ONLY => {
            found_by(Path::new(project), &names.to_string_lossy())
        }
        _ => return ExitCode::from(2),
    };
    match printed {
        Ok(listed) => {
            print!("{listed}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}
