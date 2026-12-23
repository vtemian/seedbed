use std::collections::BTreeSet;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use ignore::gitignore::{Gitignore, GitignoreBuilder};
use ignore::{DirEntry, WalkBuilder};

use crate::config::Config;
use crate::error::ProjectError;
use crate::role::{Role, roots};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub path: String,
    pub role: Role,
}

struct Selection {
    project: PathBuf,
    roots: Vec<PathBuf>,
    exclude: Gitignore,
}

impl Selection {
    fn new(project: &Path, config: &Config) -> Result<Self, ProjectError> {
        Ok(Self {
            project: project.to_path_buf(),
            roots: roots(config).map(|(root, _)| root_path(root)).collect(),
            exclude: matcher(&config.exclude).map_err(|error| walk_error(&error))?,
        })
    }

    fn keeps(&self, entry: &DirEntry) -> bool {
        let path = relative(&self.project, entry.path());
        let leads_to_a_root = self.roots.iter().any(|root| root.starts_with(path));
        let inside_a_root = self.roots.iter().any(|root| path.starts_with(root));
        let hidden = entry.file_name().as_encoded_bytes().starts_with(b".");
        if !leads_to_a_root && (!inside_a_root || hidden) {
            return false;
        }
        let is_folder = entry.file_type().is_some_and(|kind| kind.is_dir());
        !self
            .exclude
            .matched_path_or_any_parents(path, is_folder)
            .is_ignore()
    }
}

pub fn discover(project: &Path, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
    for (root, _) in roots(config) {
        check_root(project, root)?;
    }
    let project = &fs::canonicalize(project).map_err(|error| ProjectError::Unreadable {
        path: project.to_path_buf(),
        reason: error.to_string(),
    })?;
    let selection = Selection::new(project, config)?;
    let mut unreached: BTreeSet<&str> = roots(config).map(|(root, _)| root).collect();
    let mut files = Vec::new();
    for entry in walker(project, selection).build() {
        let entry = entry.map_err(|error| walk_error(&error))?;
        let path = relative(project, entry.path());
        let Some(kind) = entry.file_type() else {
            continue;
        };
        if kind.is_dir() || kind.is_file() {
            unreached.retain(|root| root_path(root) != path);
        }
        if kind.is_file() && is_python(path) {
            files.extend(source_file(config, path)?);
        }
    }
    if let Some(root) = unreached.first() {
        return Err(ProjectError::SkippedRoot {
            root: (*root).to_owned(),
        });
    }
    files.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    Ok(files)
}

fn walker(project: &Path, selection: Selection) -> WalkBuilder {
    let mut builder = WalkBuilder::new(project);
    builder
        .standard_filters(false)
        .git_ignore(true)
        .require_git(false)
        .follow_links(false)
        .filter_entry(move |entry| selection.keeps(entry));
    builder
}

fn check_root(project: &Path, root: &str) -> Result<(), ProjectError> {
    match fs::metadata(project.join(root)) {
        Ok(found) if found.is_dir() || is_python(Path::new(root)) => Ok(()),
        Ok(_) => Err(ProjectError::RootNotPython {
            root: root.to_owned(),
        }),
        Err(error) if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            Err(ProjectError::MissingRoot {
                root: root.to_owned(),
            })
        }
        Err(error) => Err(ProjectError::Unreadable {
            path: project.join(root),
            reason: error.to_string(),
        }),
    }
}

fn source_file(config: &Config, path: &Path) -> Result<Option<SourceFile>, ProjectError> {
    let parts: Option<Vec<&str>> = path.iter().map(|part| part.to_str()).collect();
    let Some(parts) = parts else {
        return Err(ProjectError::PathNotUtf8 {
            path: path.to_path_buf(),
        });
    };
    let path = parts.join("/");
    Ok(Role::of(config, &path).map(|role| SourceFile { path, role }))
}

fn root_path(root: &str) -> PathBuf {
    if root == "." {
        return PathBuf::new();
    }
    PathBuf::from(root)
}

fn relative<'path>(project: &Path, path: &'path Path) -> &'path Path {
    path.strip_prefix(project).unwrap_or(path)
}

fn is_python(path: &Path) -> bool {
    path.extension()
        .is_some_and(|suffix| suffix == "py" || suffix == "pyi")
}

fn walk_error(error: &ignore::Error) -> ProjectError {
    ProjectError::Walk {
        reason: error.to_string(),
    }
}

fn matcher(patterns: &[String]) -> Result<Gitignore, ignore::Error> {
    let mut builder = GitignoreBuilder::new("");
    for pattern in patterns {
        builder.add_line(None, pattern)?;
    }
    builder.build()
}

pub(crate) fn excludes(patterns: &[String], path: &str, is_folder: bool) -> bool {
    !path.is_empty()
        && matcher(patterns).is_ok_and(|matcher| {
            matcher
                .matched_path_or_any_parents(path, is_folder)
                .is_ignore()
        })
}

pub(crate) fn excludes_something(pattern: &str) -> bool {
    matcher(&[pattern.to_owned()]).is_ok_and(|matcher| matcher.num_ignores() == 1)
}
