use std::error::Error;
use std::fmt;
use std::path::PathBuf;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectError {
    MissingPyproject {
        path: PathBuf,
    },
    Unreadable {
        path: PathBuf,
        reason: String,
    },
    Syntax {
        line: usize,
        reason: String,
    },
    MissingTable,
    MissingKey {
        line: usize,
        table: String,
        key: &'static str,
    },
    UnknownKey {
        line: usize,
        table: String,
        key: String,
    },
    WrongType {
        line: usize,
        table: String,
        key: String,
        expected: &'static str,
        found: &'static str,
    },
    InvalidValue {
        line: usize,
        table: String,
        key: String,
        value: String,
        reason: &'static str,
    },
    UnknownRule {
        rule: String,
    },
    NoRoots,
    RepeatedRoot {
        root: String,
    },
    MissingRoot {
        root: String,
    },
    RootNotPython {
        root: String,
    },
    SkippedRoot {
        root: String,
    },
    UnmatchedPattern {
        pattern: String,
    },
    UncoveredEntry {
        key: &'static str,
        path: String,
    },
    Walk {
        reason: String,
    },
    PathNotUtf8 {
        path: PathBuf,
    },
}

impl Error for ProjectError {}

impl fmt::Display for ProjectError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingPyproject { path } => {
                write!(formatter, "{}: no such file", path.display())
            }
            Self::Unreadable { path, reason } => write!(formatter, "{}: {reason}", path.display()),
            Self::Syntax { line, reason } => write!(formatter, "pyproject.toml:{line}: {reason}"),
            Self::MissingTable => write!(formatter, "pyproject.toml: no [tool.seedbed] table"),
            Self::MissingKey { line, table, key } => {
                write!(
                    formatter,
                    "pyproject.toml:{line}: missing key `{key}` in [{table}]"
                )
            }
            Self::UnknownKey { line, table, key } => {
                write!(
                    formatter,
                    "pyproject.toml:{line}: unknown key `{key}` in [{table}]"
                )
            }
            Self::WrongType {
                line,
                table,
                key,
                expected,
                found,
            } => write!(
                formatter,
                "pyproject.toml:{line}: `{key}` in [{table}] must be {expected}, found {found}"
            ),
            Self::InvalidValue {
                line,
                table,
                key,
                value,
                reason,
            } => write!(
                formatter,
                "pyproject.toml:{line}: `{value}` for `{key}` in [{table}] {reason}"
            ),
            Self::UnknownRule { rule } => write!(
                formatter,
                "pyproject.toml: [tool.seedbed.allow.{rule}]: no rule is named `{rule}`"
            ),
            Self::NoRoots => write!(
                formatter,
                "pyproject.toml: [tool.seedbed] names no folder in `source`, `tests` or `scripts`"
            ),
            Self::RepeatedRoot { root } => {
                write!(
                    formatter,
                    "pyproject.toml: [tool.seedbed] lists the root `{root}` twice"
                )
            }
            Self::MissingRoot { root } => write!(formatter, "the root `{root}` does not exist"),
            Self::RootNotPython { root } => {
                write!(
                    formatter,
                    "the root `{root}` is neither a folder nor a Python file"
                )
            }
            Self::SkippedRoot { root } => write!(
                formatter,
                "the root `{root}` is never reached: it is git-ignored, excluded, a symbolic link or spelled in another case"
            ),
            Self::UnmatchedPattern { pattern } => {
                write!(formatter, "the pattern `{pattern}` covers no Python file")
            }
            Self::UncoveredEntry { key, path } => write!(
                formatter,
                "pyproject.toml: [tool.seedbed.owned]: the `{key}` entry `{path}` covers no Python file"
            ),
            Self::Walk { reason } => write!(formatter, "{reason}"),
            Self::PathNotUtf8 { path } => {
                write!(formatter, "{}: the path is not UTF-8", path.display())
            }
        }
    }
}
