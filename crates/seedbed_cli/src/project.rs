use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use seedbed_project::{Config, SourceFile, discover};
use seedbed_rules::{Check, Diagnostic, Report, Rule, Runner};

use crate::failure::Failure;

pub(crate) struct Analysis {
    pub(crate) root: PathBuf,
    pub(crate) rules: Vec<&'static Rule>,
    pub(crate) report: Report,
    pub(crate) partial: bool,
}

impl Analysis {
    pub(crate) fn records(&self, found: &Diagnostic) -> bool {
        let refusal = self
            .rules
            .iter()
            .any(|rule| rule.name == found.rule && matches!(rule.check, Check::Refused(_)));
        found.position.line > 0 && !refusal
    }

    pub(crate) fn looked_at(&self) -> BTreeSet<&str> {
        self.report
            .files
            .iter()
            .map(|file| file.path.as_str())
            .collect()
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
    let folder = canonical(folder, folder)?;
    let Some(root) = folder
        .ancestors()
        .find(|above| above.join("pyproject.toml").is_file())
    else {
        return Err(Failure(format!(
            "no pyproject.toml in {} or any folder above it",
            folder.display()
        )));
    };
    let config = Config::load(root)?;
    let mut files = discover(root, &config)?;
    let partial = !paths.is_empty();
    if partial {
        files = selected(root, &folder, files, paths)?;
    }
    let runner = Runner {
        root,
        config: &config,
        rules,
    };
    let report = if partial {
        runner.run_part(files)?
    } else {
        runner.run(files)?
    };
    Ok(Analysis {
        root: root.to_path_buf(),
        rules: rules.to_vec(),
        report,
        partial,
    })
}

fn canonical(path: &Path, shown: &Path) -> Result<PathBuf, Failure> {
    fs::canonicalize(path).map_err(|error| Failure(format!("`{}`: {error}", shown.display())))
}

fn selected(
    root: &Path,
    folder: &Path,
    mut files: Vec<SourceFile>,
    paths: &[PathBuf],
) -> Result<Vec<SourceFile>, Failure> {
    let mut wanted = BTreeSet::new();
    for path in paths {
        let inside = inside(root, folder, path)?;
        let mut under = files
            .iter()
            .filter(|file| is_under(&file.path, &inside))
            .peekable();
        if under.peek().is_none() {
            return Err(Failure(format!(
                "`{}`: no file of the project is there: only the Python files under the `source`, `tests` and `scripts` roots are checked",
                path.display()
            )));
        }
        wanted.extend(under.map(|file| file.path.clone()));
    }
    files.retain(|file| wanted.contains(&file.path));
    Ok(files)
}

fn inside(root: &Path, folder: &Path, path: &Path) -> Result<String, Failure> {
    let full = canonical(&folder.join(path), path)?;
    let Ok(relative) = full.strip_prefix(root) else {
        return Err(Failure(format!(
            "`{}` is outside the project at {}",
            path.display(),
            root.display()
        )));
    };
    let parts: Vec<_> = relative.iter().map(|part| part.to_string_lossy()).collect();
    Ok(parts.join("/"))
}

fn is_under(file: &str, inside: &str) -> bool {
    inside.is_empty()
        || file
            .strip_prefix(inside)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}
