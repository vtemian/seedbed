mod baseline;
mod command;
mod failure;
mod output;
mod project;

use std::env;
use std::ffi::OsString;
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use seedbed_rules::Rule;

use command::Answer;
use failure::Failure;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Clean,
    Findings,
    Failed,
}

impl From<Status> for ExitCode {
    fn from(status: Status) -> Self {
        match status {
            Status::Clean => ExitCode::SUCCESS,
            Status::Findings => ExitCode::from(1),
            Status::Failed => ExitCode::from(2),
        }
    }
}

pub struct Session<'run> {
    pub arguments: &'run [OsString],
    pub folder: &'run Path,
    pub ci: bool,
    pub out: &'run mut dyn Write,
    pub err: &'run mut dyn Write,
}

#[must_use]
pub fn run(extra_rules: &[&'static Rule]) -> ExitCode {
    let arguments: Vec<OsString> = env::args_os().skip(1).collect();
    let folder = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let session = Session {
        arguments: &arguments,
        folder: &folder,
        ci: env::var_os("CI").is_some_and(|value| !value.is_empty()),
        out: &mut io::stdout().lock(),
        err: &mut io::stderr().lock(),
    };
    execute(session, extra_rules).into()
}

#[must_use]
pub fn execute(session: Session<'_>, extra_rules: &[&'static Rule]) -> Status {
    let answer = command::answer(&session, extra_rules).unwrap_or_else(|failure| Answer {
        out: String::new(),
        err: format!("seedbed: {failure}\n"),
        status: Status::Failed,
    });
    let Session { out, err, .. } = session;
    let written = write(out, &answer.out).and_then(|()| write(err, &answer.err));
    match written {
        Ok(()) => answer.status,
        Err(_) => Status::Failed,
    }
}

fn write(to: &mut dyn Write, text: &str) -> Result<(), Failure> {
    match to.write_all(text.as_bytes()).and_then(|()| to.flush()) {
        Err(error) if error.kind() != ErrorKind::BrokenPipe => {
            Err(Failure::new(&error.to_string()))
        }
        Ok(()) | Err(_) => Ok(()),
    }
}
