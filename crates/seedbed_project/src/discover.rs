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

pub struct SourceTree(Walked);

pub struct Tree(Walked);

struct Walked {
    found: Vec<Found>,
    unreadable: Vec<(PathBuf, ProjectError)>,
}

struct Found {
    path: PathBuf,
    is_folder: bool,
}

struct Opened {
    layer: Option<Layer>,
    kept: Vec<Found>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    Roots,
    Shown,
}

struct Selection<'config> {
    roots: Vec<&'config PathPattern>,
    reach: Reach,
    exclude: Gitignore,
}

impl<'config> Selection<'config> {
    fn new(config: &'config Config, reach: Reach) -> Result<Self, ProjectError> {
        Ok(Self {
            roots: roots(config).map(|(root, _)| root).collect(),
            reach,
            exclude: matcher(&config.exclude).map_err(|error| walk_error(&error))?,
        })
    }

    fn keeps(&self, path: &Path, is_folder: bool) -> bool {
        let is_wanted =
            (self.reach == Reach::Shown && is_shown(path)) || walks(&self.roots, path, is_folder);
        is_wanted
            && !self
                .exclude
                .matched_path_or_any_parents(path, is_folder)
                .is_ignore()
    }
}

impl SourceTree {
    pub fn new(project: &Path, config: &Config) -> Result<Self, ProjectError> {
        Walked::walk(project, config, (Reach::Roots, Ignores::default())).map(Self)
    }

    pub fn sources(&self, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
        self.0.sources(config)
    }

    pub fn folders(&self) -> impl Iterator<Item = &Path> {
        let folders = self.0.found.iter().filter(|found| found.is_folder);
        folders.map(|folder| folder.path.as_path())
    }
}

impl Tree {
    pub fn new(project: &Path, config: &Config) -> Result<Self, ProjectError> {
        Walked::walk(project, config, (Reach::Shown, Ignores::default())).map(Self)
    }

    pub fn sources(&self, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
        self.0.sources(config)
    }

    pub fn templates(&self, config: &Config) -> Result<Vec<String>, ProjectError> {
        let at_the_top = PathPattern::new(TEMPLATES);
        let roots = roots(config).map(|(root, _)| root);
        let roots: Vec<&PathPattern> = roots.chain(&at_the_top).collect();
        self.0.refuse_unreadable(&roots)?;
        let mut templates = Vec::new();
        for found in &self.0.found {
            if !found.is_folder && is_template(&found.path) && walks(&roots, &found.path, false) {
                templates.push(written(&found.path)?);
            }
        }
        templates.sort_unstable();
        Ok(templates)
    }

    #[must_use]
    pub fn listed(&self, within: &str) -> Listing {
        let within = Path::new(within);
        let files = self.0.found.iter().filter(|found| {
            !found.is_folder
                && found.path.starts_with(within)
                && is_shown(&found.path)
                && found.path.to_str().is_some()
        });
        let mut files: Vec<String> = files.map(|found| slashed(&found.path)).collect();
        files.sort_unstable();
        let unreadable = self.0.unreadable.iter().filter(|(folder, _)| {
            is_shown(folder) && (folder.starts_with(within) || within.starts_with(folder))
        });
        let mut unreadable: Vec<(String, String)> = unreadable
            .map(|(folder, error)| (slashed(folder), reason_of(error)))
            .collect();
        unreadable.sort_unstable();
        Listing { files, unreadable }
    }
}

impl Walked {
    fn walk(
        project: &Path,
        config: &Config,
        (reach, ignores): (Reach, Ignores),
    ) -> Result<Self, ProjectError> {
        for root in plain_roots(config) {
            check_root(project, root)?;
        }
        let project = &canonical(project)?;
        reached(project, &Selection::new(config, reach)?, ignores)
    }

    fn sources(&self, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
        let roots: Vec<&PathPattern> = roots(config).map(|(root, _)| root).collect();
        self.refuse_unreadable(&roots)?;
        let mut unreached: BTreeSet<&str> = plain_roots(config).collect();
        unreached.remove(".");
        let mut files = Vec::new();
        for found in &self.found {
            unreached.retain(|root| Path::new(root) != found.path);
            if !found.is_folder && is_python(&found.path) && walks(&roots, &found.path, false) {
                files.extend(source_file(config, &found.path)?);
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

    fn refuse_unreadable(&self, roots: &[&PathPattern]) -> Result<(), ProjectError> {
        let mut unreadable = self.unreadable.iter();
        match unreadable.find(|(folder, _)| walks(roots, folder, true)) {
            Some((_, error)) => Err(error.clone()),
            None => Ok(()),
        }
    }
}

fn walks(roots: &[&PathPattern], path: &Path, is_folder: bool) -> bool {
    let written = slashed(path);
    roots.iter().any(|root| root.walks(&written, is_folder))
}

fn is_shown(path: &Path) -> bool {
    !path
        .iter()
        .any(|name| name.as_encoded_bytes().starts_with(b"."))
}

fn slashed(path: &Path) -> String {
    let parts: Vec<_> = path.iter().map(|part| part.to_string_lossy()).collect();
    parts.join("/")
}

pub fn discover(project: &Path, config: &Config) -> Result<Vec<SourceFile>, ProjectError> {
    SourceTree::new(project, config)?.sources(config)
}

#[must_use]
pub fn hidden_by_ignores(project: &Path, config: &Config) -> bool {
    Walked::walk(project, config, (Reach::Roots, Ignores::disregarded()))
        .and_then(|tree| tree.sources(config))
        .is_ok_and(|files| !files.is_empty())
}

fn reason_of(error: &ProjectError) -> String {
    if let ProjectError::Unreadable { reason, .. } = error {
        return reason.clone();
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

fn canonical(project: &Path) -> Result<PathBuf, ProjectError> {
    fs::canonicalize(project).map_err(|error| unreadable(project, &error))
}

fn reached(
    project: &Path,
    selection: &Selection<'_>,
    mut ignores: Ignores,
) -> Result<Walked, ProjectError> {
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
            let folders = opened.kept.iter().filter(|found| found.is_folder);
            below.extend(folders.map(|folder| (project.join(&folder.path), above)));
            found.extend(opened.kept);
        }
        level = below;
    }
    unreadable.sort_by(|(left, _), (right, _)| left.cmp(right));
    Ok(Walked { found, unreadable })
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
            kept.push(Found {
                path: path.to_path_buf(),
                is_folder,
            });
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
