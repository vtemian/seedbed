use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use seedbed_project::{
    Config, PathPattern, SourceFile, Tree, contains, discover, unmatched_pattern,
};
use seedbed_rules::{Check, Diagnostic, Report, Rule, Runner};

use crate::failure::Failure;
use crate::output::on_one_line;

pub(crate) struct Analysis {
    pub(crate) root: PathBuf,
    pub(crate) rules: Vec<&'static Rule>,
    pub(crate) report: Report,
    pub(crate) partial: bool,
    pub(crate) skipped: Vec<String>,
    pub(crate) discover: Duration,
    known: BTreeSet<String>,
    folders: Vec<String>,
}

#[derive(Default)]
struct Selection {
    named: Vec<String>,
    folders: Vec<String>,
    wanted: BTreeSet<String>,
    skipped: Vec<String>,
}

struct Project<'run> {
    root: &'run Path,
    folder: &'run Path,
    config: &'run Config,
}

impl Analysis {
    pub(crate) fn records(&self, found: &Diagnostic) -> bool {
        let refusal = self
            .rules
            .iter()
            .any(|rule| rule.name == found.rule && matches!(rule.check, Check::Refused(_)));
        !found.fault && !refusal
    }

    pub(crate) fn looked_at(&self) -> BTreeSet<&str> {
        self.report
            .files
            .iter()
            .map(|file| file.path.as_str())
            .collect()
    }

    pub(crate) fn path_of<'key>(&self, key: &'key str) -> Option<&'key str> {
        paths_in(key)
            .filter(|path| self.known.contains(*path))
            .last()
    }

    pub(crate) fn removed(&self, key: &str) -> bool {
        self.folders.iter().any(|folder| contains(folder, key))
            && !paths_in(key).any(|path| self.root.join(path).is_file())
    }

    pub(crate) fn misses_project_rules(&self) -> bool {
        !self.report.refused.is_empty()
            && self.rules.iter().any(|rule| rule.check.reads_every_file())
    }

    pub(crate) fn refused(&self) -> BTreeSet<&str> {
        self.report
            .refused
            .iter()
            .map(|id| self.report.path(*id))
            .collect()
    }
}

pub(crate) fn analyse(
    folder: &Path,
    rules: &[&'static Rule],
    paths: &[PathBuf],
) -> Result<Analysis, Failure> {
    let started = Instant::now();
    let folder = canonical(folder, folder)?;
    let Some(root) = folder
        .ancestors()
        .find(|above| above.join("pyproject.toml").symlink_metadata().is_ok())
    else {
        return Err(Failure::new(&format!(
            "no pyproject.toml in {} or any folder above it",
            folder.display()
        )));
    };
    let config = Config::load(root)?;
    let tree = if paths.is_empty() {
        Some(Tree::new(root, &config)?)
    } else {
        None
    };
    let mut files = match &tree {
        Some(tree) => tree.sources(&config)?,
        None => discover(root, &config)?,
    };
    let known = files.iter().map(|file| file.path.clone()).collect();
    let project = Project {
        root,
        folder: &folder,
        config: &config,
    };
    let selection = project.select(&files, paths)?;
    let partial = !paths.is_empty() && !project.covers_every_root(&files, &selection);
    if !partial {
        refuse_missing_files(root, &config, &files)?;
    }
    let tree = match tree {
        Some(tree) => Some(tree),
        None if partial => None,
        None => Some(Tree::new(root, &config)?),
    };
    if partial {
        files.retain(|file| selection.wanted.contains(&file.path));
    }
    let discover = started.elapsed();
    let runner = Runner {
        root,
        config: &config,
        rules,
    };
    let report = match &tree {
        Some(tree) => runner.run(files, tree)?,
        None => runner.run_part(files)?,
    };
    Ok(Analysis {
        root: root.to_path_buf(),
        rules: rules.to_vec(),
        report,
        partial,
        skipped: selection.skipped,
        discover,
        known,
        folders: selection.folders,
    })
}

fn refuse_missing_files(root: &Path, config: &Config, files: &[SourceFile]) -> Result<(), Failure> {
    let hidden = files.is_empty() && seedbed_project::hidden_by_ignores(root, config);
    if !hidden {
        unmatched_pattern(config, files)?;
    }
    if !files.is_empty() {
        return Ok(());
    }
    let why = if hidden {
        ": ignore files hide them"
    } else {
        ""
    };
    Err(Failure::new(&format!("no Python file found{why}")))
}

fn canonical(path: &Path, shown: &Path) -> Result<PathBuf, Failure> {
    fs::canonicalize(path).map_err(|error| Failure::new(&format!("`{}`: {error}", shown.display())))
}

impl Project<'_> {
    fn select(&self, files: &[SourceFile], paths: &[PathBuf]) -> Result<Selection, Failure> {
        let mut selection = Selection::default();
        for path in paths {
            self.name(files, path, &mut selection)?;
        }
        Ok(selection)
    }

    fn name(
        &self,
        files: &[SourceFile],
        path: &Path,
        selection: &mut Selection,
    ) -> Result<(), Failure> {
        let full = canonical(&self.folder.join(path), path)?;
        let shown = path.display().to_string();
        let Some(inside) = self.inside(&full) else {
            let why = format!("outside the project at {}", self.root.display());
            selection.skipped.push(skipped(&shown, &why));
            return Ok(());
        };
        let under: Vec<String> = files
            .iter()
            .filter(|file| contains(&inside, &file.path))
            .map(|file| file.path.clone())
            .collect();
        let is_folder = full.is_dir();
        let excluded = self.config.excludes(&inside, is_folder);
        let empty = under.is_empty();
        if empty {
            let why = self.why_not(&inside, is_folder, excluded);
            selection.skipped.push(skipped(&shown, why));
        }
        selection.wanted.extend(under);
        if empty && (excluded || !self.touches_a_root(&inside, is_folder)) {
            return Ok(());
        }
        if is_folder {
            selection.folders.push(inside.clone());
        }
        selection.named.push(inside);
        Ok(())
    }

    fn inside(&self, full: &Path) -> Option<String> {
        let relative = full.strip_prefix(self.root).ok()?;
        let parts: Vec<_> = relative.iter().map(|part| part.to_string_lossy()).collect();
        Some(parts.join("/"))
    }

    fn roots(&self) -> impl Iterator<Item = &PathPattern> {
        let config = self.config;
        config
            .source
            .iter()
            .chain(&config.tests)
            .chain(&config.scripts)
    }

    fn touches_a_root(&self, inside: &str, is_folder: bool) -> bool {
        self.roots()
            .any(|root| root.covers(inside) || (is_folder && root.may_cover_below(inside)))
    }

    fn covers_every_root(&self, files: &[SourceFile], selection: &Selection) -> bool {
        !selection.named.is_empty()
            && self.roots().all(|root| {
                if root.is_pattern() {
                    return files
                        .iter()
                        .filter(|file| root.covers(&file.path))
                        .all(|file| selection.wanted.contains(&file.path));
                }
                let root = match root.as_str() {
                    "." => "",
                    written => written,
                };
                selection.named.iter().any(|path| contains(path, root))
            })
    }

    fn why_not(&self, inside: &str, is_folder: bool, excluded: bool) -> &'static str {
        if !self.touches_a_root(inside, is_folder) {
            return "outside the source, tests and scripts roots";
        }
        if excluded {
            return "excluded";
        }
        let python = Path::new(inside)
            .extension()
            .is_some_and(|suffix| suffix == "py" || suffix == "pyi");
        if !is_folder && !python {
            return "not a Python file";
        }
        "not a file of this project"
    }
}

fn skipped(path: &str, why: &str) -> String {
    format!("seedbed: skipped `{}`: {why}\n", on_one_line(path))
}

fn paths_in(key: &str) -> impl Iterator<Item = &str> {
    key.match_indices("::")
        .filter_map(move |(at, _)| key.get(..at))
}
