use std::fmt;

use seedbed_project::ProjectError;

use crate::output::on_one_line;

pub(crate) struct Failure(String);

impl Failure {
    pub(crate) fn new(reason: &str) -> Self {
        Self(on_one_line(reason))
    }

    pub(crate) fn followed_by(self, usage: &str) -> Self {
        Self(format!("{}\n{usage}", self.0))
    }
}

impl From<ProjectError> for Failure {
    fn from(error: ProjectError) -> Self {
        Self::new(&error.to_string())
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}
