use seedbed_project::Role;

use crate::diagnostic::{Diagnostics, ProjectDiagnostics};
use crate::run::{FileContext, ProjectContext, RefusedFile};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    House,
    Ruff(&'static str),
    Pylint(&'static str),
}

#[derive(Clone, Copy)]
pub enum Check {
    File(fn(&FileContext<'_>, &mut Diagnostics)),
    Project(fn(&ProjectContext<'_>, &mut ProjectDiagnostics)),
    Refused(fn(&RefusedFile<'_>, &mut Diagnostics)),
    FileAndProject {
        file: fn(&FileContext<'_>, &mut Diagnostics),
        project: fn(&ProjectContext<'_>, &mut ProjectDiagnostics),
    },
}

impl Check {
    #[must_use]
    pub fn reads_every_file(self) -> bool {
        match self {
            Self::Project(_) | Self::FileAndProject { .. } => true,
            Self::File(_) | Self::Refused(_) => false,
        }
    }
}

pub struct Rule {
    pub name: &'static str,
    pub summary: &'static str,
    pub advice: &'static str,
    pub origin: Origin,
    pub exempt_roles: &'static [Role],
    pub check: Check,
}

impl Rule {
    pub(crate) const fn checked_by(&self, check: Check) -> Self {
        Self { check, ..*self }
    }
}
