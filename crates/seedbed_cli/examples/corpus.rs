use std::collections::BTreeSet;
use std::env;
use std::ffi::OsString;
use std::path::Path;
use std::process::ExitCode;

use seedbed_project::{Config, ProjectError, Role, discover};
use seedbed_rules::{Runner, all, unexempted};

const UNEXEMPTED: &str = "--unexempted";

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

fn found_without_exemptions(project: &Path) -> Result<String, ProjectError> {
    let mut config = Config::load(project)?;
    config.allow.clear();
    let files = discover(project, &config)?;
    let runner = Runner {
        root: project,
        config: &config,
        rules: unexempted(),
    };
    let mut report = runner.run(files)?;
    if !report.refused.is_empty() {
        let refused: BTreeSet<&str> = report.refused.iter().map(|id| report.path(*id)).collect();
        let readable = report.files.iter();
        let readable = readable.filter(|file| !refused.contains(file.path.as_str()));
        report = runner.run(readable.cloned().collect())?;
    }
    let found = report.diagnostics.iter().map(|found| {
        let path = report.path(found.path);
        let line = found.position.line;
        format!("{}\t{path}\t{line}\t{}\n", found.rule, found.message)
    });
    Ok(found.collect())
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
    reason = "this example exists to print the files of a project, the roles each rule skips and what a rule finds without its exemptions"
)]
fn main() -> ExitCode {
    let arguments: Vec<OsString> = env::args_os().skip(1).collect();
    let printed = match arguments.as_slice() {
        [project] => listing(Path::new(project)),
        [project, mode] if mode == UNEXEMPTED => found_without_exemptions(Path::new(project)),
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
