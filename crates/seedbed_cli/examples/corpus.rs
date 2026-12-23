use std::env;
use std::path::Path;
use std::process::ExitCode;

use seedbed_project::{Config, ProjectError, Role, discover};
use seedbed_rules::all;

fn listing(project: &Path) -> Result<String, ProjectError> {
    let files = discover(project, &Config::load(project)?)?;
    let files = files
        .iter()
        .map(|file| format!("file\t{}\t{}\n", file.path, role_name(file.role)));
    let rules = all().iter().map(|rule| {
        let exempt: Vec<&str> = rule.exempt_roles.iter().copied().map(role_name).collect();
        format!("rule\t{}\t{}\n", rule.name, exempt.join(","))
    });
    Ok(files.chain(rules).collect())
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
    reason = "this example exists to print the files of a project and the roles each rule skips"
)]
fn main() -> ExitCode {
    let Some(project) = env::args_os().nth(1) else {
        return ExitCode::from(2);
    };
    match listing(Path::new(&project)) {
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
