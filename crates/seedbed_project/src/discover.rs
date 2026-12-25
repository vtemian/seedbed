use std::collections::BTreeSet;
use std::fs::{self, FileType};
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use ignore::gitignore::{Gitignore, GitignoreBuilder};

use crate::config::Config;
use crate::error::ProjectError;
use crate::ignores::{IGNORE_FILE, Ignores, Layer, literal_braces};
use crate::parallel::{in_parallel, worker_count};
use crate::pattern::PathPattern;
use crate::role::{Role, roots};

const TEMPLATES: &str = "templates";
const FOLDERS_PER_WORKER: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub path: String,
    pub role: Role,
}

pub struct Listing {
    pub files: Vec<String>,
    pub unreadable: Vec<(String, String)>,
}

struct Reached {
    found: Vec<(PathBuf, bool)>,
    unreadable: Vec<(PathBuf, ProjectError)>,
}

impl Reached {
    fn complete(self) -> Result<Vec<(PathBuf, bool)>, ProjectError> {
        match self.unreadable.into_iter().next() {
            Some((_, error)) => Err(error),
            None => Ok(self.found),
        }
    }
}

struct Opened {
    layer: Option<Layer>,
    kept: Vec<(PathBuf, bool)>,
}

enum Scope<'config> {
    Roots(Vec<&'config PathPattern>),
    Shown(&'config Path),
}

struct Selection<'config> {
    scope: Scope<'config>,
    exclude: Gitignore,
}

impl<'config> Selection<'config> {
    fn new(config: &'config Config) -> Result<Self, ProjectError> {
        Ok(Self {
            scope: Scope::Roots(roots(config).map(|(root, _)| root).collect()),
            exclude: matcher(&config.exclude).map_err(|error| walk_error(&error))?,
        })
    }

    fn keeps(&self, path: &Path, is_folder: bool) -> bool {
        let in_scope = match &self.scope {
            Scope::Roots(roots) => {
                let written = slashed(path);
                roots.iter().any(|root| root.walks(&written, is_folder))
            }
            Scope::Shown(within) => {
                (path.starts_with(within) || (is_folder && within.starts_with(path)))
                    && !is_hidden(path)
            }
        };
        in_scope
            && !self
                .exclude
                .matched_path_or_any_parents(path, is_folder)
                .is_ignore()
    }
}

fn is_hidden(path: &Path) -> bool {
    path.file_name()
        .is_some_and(|name| name.to_string_lossy().starts_with('.'))
}

fn slashed(path: &Path) -> String {
    let parts: Vec<_> = path.iter().map(|part| part.to_string_lossy()).collect();
    parts.join("/")
}

pub fn discover(project: &Path, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
    walk(project, config, Ignores::default())
}

#[must_use]
pub fn hidden_by_ignores(project: &Path, config: &Config) -> bool {
    walk(project, config, Ignores::disregarded()).is_ok_and(|files| !files.is_empty())
}

pub fn listed_files(
    project: &Path,
    config: &Config,
    within: &str,
) -> Result<Listing, ProjectError> {
    let project = &canonical(project)?;
    let selection = Selection {
        scope: Scope::Shown(Path::new(within)),
        exclude: matcher(&config.exclude).map_err(|error| walk_error(&error))?,
    };
    let reached = reached(project, &selection, Ignores::default())?;
    let mut files: Vec<String> = reached
        .found
        .into_iter()
        .filter(|(path, is_folder)| !is_folder && path.to_str().is_some())
        .map(|(path, _)| slashed(&path))
        .collect();
    files.sort_unstable();
    let mut unreadable: Vec<(String, String)> = reached
        .unreadable
        .into_iter()
        .map(|(folder, error)| (slashed(&folder), reason_of(error)))
        .collect();
    unreadable.sort_unstable();
    Ok(Listing { files, unreadable })
}

fn reason_of(error: ProjectError) -> String {
    if let ProjectError::Unreadable { reason, .. } = error {
        return reason;
    }
    error.to_string()
}

pub fn unmatched_pattern(config: &Config, files: &[SourceFile]) -> Result<(), ProjectError> {
    let unmatched = roots(config)
        .map(|(root, _)| root)
        .filter(|root| root.is_pattern())
        .find(|root| !files.iter().any(|file| root.covers(&file.path)));
    match unmatched {
        Some(root) => Err(ProjectError::UnmatchedPattern {
            pattern: root.as_str().to_owned(),
        }),
        None => uncovered_entry(config, files),
    }
}

fn uncovered_entry(config: &Config, files: &[SourceFile]) -> Result<(), ProjectError> {
    let entries = config.owned.iter().flat_map(|owned| {
        let owners = owned.owners.iter().map(|entry| ("owners", entry));
        owners.chain(owned.within.iter().map(|entry| ("within", entry)))
    });
    let mut uncovered =
        entries.filter(|(_, entry)| !files.iter().any(|file| entry.covers(&file.path)));
    match uncovered.next() {
        Some((key, entry)) => Err(ProjectError::UncoveredEntry {
            key,
            path: entry.as_str().to_owned(),
        }),
        None => Ok(()),
    }
}

fn walk(
    project: &Path,
    config: &Config,
    ignores: Ignores,
) -> Result<Vec<SourceFile>, ProjectError> {
    for root in plain_roots(config) {
        check_root(project, root)?;
    }
    let project = &canonical(project)?;
    let selection = Selection::new(config)?;
    let mut unreached: BTreeSet<&str> = plain_roots(config).collect();
    unreached.remove(".");
    let mut files = Vec::new();
    for (path, is_folder) in reached(project, &selection, ignores)?.complete()? {
        unreached.retain(|root| Path::new(root) != path);
        if !is_folder && is_python(&path) {
            files.extend(source_file(config, &path)?);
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

pub fn templates(project: &Path, config: &Config) -> Result<Vec<String>, ProjectError> {
    let project = &canonical(project)?;
    let at_the_top = PathPattern::new(TEMPLATES);
    let mut selection = Selection::new(config)?;
    if let Scope::Roots(roots) = &mut selection.scope {
        roots.extend(at_the_top.as_ref());
    }
    let mut found = Vec::new();
    for (path, is_folder) in reached(project, &selection, Ignores::default())?.complete()? {
        if !is_folder && is_template(&path) {
            found.push(written(&path)?);
        }
    }
    found.sort_unstable();
    Ok(found)
}

fn canonical(project: &Path) -> Result<PathBuf, ProjectError> {
    fs::canonicalize(project).map_err(|error| unreadable(project, &error))
}

fn reached(
    project: &Path,
    selection: &Selection<'_>,
    mut ignores: Ignores,
) -> Result<Reached, ProjectError> {
    let above = ignores.above(project)?;
    let mut level = vec![(project.to_path_buf(), above)];
    let mut found = Vec::new();
    let mut unreadable = Vec::new();
    while !level.is_empty() {
        let workers = worker_count(level.len() / FOLDERS_PER_WORKER);
        let opened = in_parallel(&level, workers, |_, (folder, above)| {
            open(project, folder, selection, (&ignores, *above))
        });
        let mut below = Vec::new();
        for ((folder, above), opened) in level.into_iter().zip(opened) {
            let opened = match opened {
                Ok(opened) => opened,
                Err(error) if folder != project => {
                    unreadable.push((relative(project, &folder).to_path_buf(), error));
                    continue;
                }
                Err(error) => return Err(error),
            };
            let above = ignores.add(opened.layer).or(above);
            let folders = opened.kept.iter().filter(|(_, is_folder)| *is_folder);
            below.extend(folders.map(|(path, _)| (project.join(path), above)));
            found.extend(opened.kept);
        }
        level = below;
    }
    unreadable.sort_by(|(left, _), (right, _)| left.cmp(right));
    Ok(Reached { found, unreadable })
}

fn open(
    project: &Path,
    folder: &Path,
    selection: &Selection<'_>,
    (ignores, above): (&Ignores, Option<usize>),
) -> Result<Opened, ProjectError> {
    let listed = entries(folder)?;
    let layer = if listed.iter().any(|(path, _)| is_ignore_file(path)) {
        ignores.read(folder, above)?
    } else {
        None
    };
    let mut kept = Vec::new();
    for (full, kind) in listed {
        let path = relative(project, &full);
        let is_folder = kind.is_dir();
        if (is_folder || kind.is_file())
            && selection.keeps(path, is_folder)
            && !ignores.ignores(layer.as_ref(), above, &full, is_folder)
        {
            kept.push((path.to_path_buf(), is_folder));
        }
    }
    Ok(Opened { layer, kept })
}

fn is_ignore_file(path: &Path) -> bool {
    path.file_name()
        .is_some_and(|name| name.eq_ignore_ascii_case(IGNORE_FILE))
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
    let path = written(path)?;
    Ok(Role::of(config, &path).map(|role| SourceFile { path, role }))
}

fn written(path: &Path) -> Result<String, ProjectError> {
    let parts: Option<Vec<&str>> = path.iter().map(|part| part.to_str()).collect();
    let Some(parts) = parts else {
        return Err(ProjectError::PathNotUtf8 {
            path: path.to_path_buf(),
        });
    };
    Ok(parts.join("/"))
}

fn is_template(path: &Path) -> bool {
    path.extension().is_some_and(|suffix| suffix == "html")
        && path
            .parent()
            .is_some_and(|folder| folder.iter().any(|part| part == TEMPLATES))
}

fn plain_roots(config: &Config) -> impl Iterator<Item = &str> {
    roots(config)
        .filter(|(root, _)| !root.is_pattern())
        .map(|(root, _)| root.as_str())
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
