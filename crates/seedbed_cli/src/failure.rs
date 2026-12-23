use std::fmt;

use seedbed_project::ProjectError;

pub(crate) struct Failure(pub(crate) String);

impl From<ProjectError> for Failure {
    fn from(error: ProjectError) -> Self {
        Self(error.to_string())
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}
