use std::collections::BTreeSet;
use std::fs::{self, FileType};
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use ignore::gitignore::{Gitignore, GitignoreBuilder};

use crate::config::Config;
use crate::error::ProjectError;
use crate::ignores::{Ignores, literal_braces};
use crate::role::{Role, roots};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub path: String,
    pub role: Role,
}

struct Selection {
    roots: Vec<PathBuf>,
    exclude: Gitignore,
}

impl Selection {
    fn new(config: &Config) -> Result<Self, ProjectError> {
        Ok(Self {
            roots: roots(config).map(|(root, _)| root_path(root)).collect(),
            exclude: matcher(&config.exclude).map_err(|error| walk_error(&error))?,
        })
    }

    fn keeps(&self, path: &Path, is_folder: bool) -> bool {
        let leads_to_a_root = self.roots.iter().any(|root| root.starts_with(path));
        let inside_a_root = self.roots.iter().any(|root| path.starts_with(root));
        let hidden = path
            .file_name()
            .is_some_and(|name| name.as_encoded_bytes().starts_with(b"."));
        if !leads_to_a_root && (!inside_a_root || hidden) {
            return false;
        }
        !self
            .exclude
            .matched_path_or_any_parents(path, is_folder)
            .is_ignore()
    }
}

pub fn discover(project: &Path, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
    walk(project, config, Ignores::default())
}

#[must_use]
pub fn hidden_by_ignores(project: &Path, config: &Config) -> bool {
    walk(project, config, Ignores::disregarded()).is_ok_and(|files| !files.is_empty())
}

fn walk(
    project: &Path,
    config: &Config,
    mut ignores: Ignores,
) -> Result<Vec<SourceFile>, ProjectError> {
    for (root, _) in roots(config) {
        check_root(project, root)?;
    }
    let project = &fs::canonicalize(project).map_err(|error| unreadable(project, &error))?;
    let selection = Selection::new(config)?;
    let mut unreached: BTreeSet<&str> = roots(config).map(|(root, _)| root).collect();
    unreached.retain(|root| !root_path(root).as_os_str().is_empty());
    let above = ignores.above(project)?;
    let mut waiting = vec![(project.clone(), above)];
    let mut files = Vec::new();
    while let Some((folder, above)) = waiting.pop() {
        let layer = ignores.enter(&folder, above)?;
        for (full, kind) in entries(&folder)? {
            let path = relative(project, &full);
            let is_folder = kind.is_dir();
            let skipped = !(is_folder || kind.is_file())
                || !selection.keeps(path, is_folder)
                || ignores.ignores(layer, &full, is_folder);
            if skipped {
                continue;
            }
            unreached.retain(|root| root_path(root) != path);
            if is_folder {
                waiting.push((full, layer));
            } else if is_python(path) {
                files.extend(source_file(config, path)?);
            }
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

fn entries(folder: &Path) -> Result<Vec<(PathBuf, FileType)>, ProjectError> {
    fs::read_dir(folder)
        .and_then(|listed| {
            listed
                .map(|entry| entry.and_then(|entry| Ok((entry.path(), entry.file_type()?))))
                .collect()
        })
        .map_err(|error| unreadable(folder, &error))
}

fn unreadable(path: &Path, error: &io::Error) -> ProjectError {
    ProjectError::Unreadable {
        path: path.to_path_buf(),
        reason: error.to_string(),
    }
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
        builder.add_line(None, &literal_braces(pattern))?;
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
