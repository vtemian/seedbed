use std::path::{Path, PathBuf};

use crate::config::Config;
use crate::pattern::PathPattern;
use crate::role::{Role, roots};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub is_package: bool,
    pub is_private: bool,
    pub is_in_package: bool,
}

impl Module {
    #[must_use]
    pub fn package(&self) -> &str {
        if self.is_package {
            return &self.name;
        }
        self.name
            .rsplit_once('.')
            .map_or("", |(package, _)| package)
    }

    #[must_use]
    pub fn resolve(&self, level: u32, target: Option<&str>) -> Option<String> {
        if level == 0 {
            return target.map(str::to_owned);
        }
        let mut base = Some(self.package()).filter(|package| !package.is_empty())?;
        for _ in 1..level {
            (base, _) = base.rsplit_once('.')?;
        }
        Some(match target {
            Some(target) => format!("{base}.{target}"),
            None => base.to_owned(),
        })
    }
}

#[derive(Clone, Debug)]
struct ModuleRoot {
    path: PathPattern,
    import_folder: String,
    is_source: bool,
}

#[derive(Clone, Debug)]
pub struct ModuleRoots {
    project: PathBuf,
    roots: Vec<ModuleRoot>,
    patterns: Vec<(PathPattern, bool)>,
}

struct Candidate<'run> {
    depth: usize,
    is_source: bool,
    import_folder: Option<&'run str>,
}

impl ModuleRoots {
    #[must_use]
    pub fn new(project: &Path, config: &Config) -> Self {
        let mut found = Self {
            project: project.to_path_buf(),
            roots: Vec::new(),
            patterns: Vec::new(),
        };
        for (root, role) in roots(config) {
            let is_source = role == Role::Production;
            let path = root.without_trailing_double_stars();
            if path.is_pattern() {
                found.patterns.push((path, is_source));
                continue;
            }
            found.roots.push(ModuleRoot {
                import_folder: import_folder(project, path.as_str()).to_owned(),
                path,
                is_source,
            });
        }
        found
    }

    #[must_use]
    pub fn module_of(&self, path: &str) -> Option<Module> {
        let root = self.naming_root(path)?;
        let folder = root
            .import_folder
            .unwrap_or_else(|| import_folder(&self.project, prefix(path, root.depth)));
        let inside = match folder {
            "." => path,
            folder => path.strip_prefix(folder)?.strip_prefix('/')?,
        };
        let stem = inside
            .strip_suffix(".py")
            .or_else(|| inside.strip_suffix(".pyi"))?;
        if stem.contains('.') {
            return None;
        }
        let package = stem.strip_suffix("/__init__");
        let name = package.unwrap_or(stem);
        if name == "__init__" {
            return None;
        }
        Some(Module {
            name: name.replace('/', "."),
            is_package: package.is_some(),
            is_private: is_private_module(&self.project, path),
            is_in_package: is_package(&self.project.join(parent(path))),
        })
    }

    fn naming_root<'run>(&'run self, path: &'run str) -> Option<Candidate<'run>> {
        let plain = self.roots.iter().filter_map(|root| {
            Some(Candidate {
                depth: root.path.matched_depths(path).next()?,
                is_source: root.is_source,
                import_folder: Some(&root.import_folder),
            })
        });
        let matched = self.patterns.iter().flat_map(|(pattern, is_source)| {
            pattern.matched_depths(path).map(|depth| Candidate {
                depth,
                is_source: *is_source,
                import_folder: None,
            })
        });
        let mut candidates: Vec<Candidate<'run>> = plain.chain(matched).collect();
        candidates.sort_by_key(|candidate| candidate.depth);
        let source = candidates.iter().rposition(|candidate| candidate.is_source);
        candidates.into_iter().nth(source.unwrap_or(0))
    }
}

fn prefix(path: &str, depth: usize) -> &str {
    if depth == 0 {
        return ".";
    }
    let end = path.match_indices('/').nth(depth - 1);
    end.and_then(|(end, _)| path.get(..end)).unwrap_or(path)
}

fn import_folder<'root>(project: &Path, root: &'root str) -> &'root str {
    let mut folder = root;
    if project.join(root).is_file() {
        folder = parent(root);
    }
    while folder != "." && is_package(&project.join(folder)) {
        folder = parent(folder);
    }
    folder
}

fn is_package(folder: &Path) -> bool {
    folder.join("__init__.py").is_file() || folder.join("__init__.pyi").is_file()
}

fn is_private_module(project: &Path, path: &str) -> bool {
    let is_private =
        |name: &str| name.starts_with('_') && !(name.starts_with("__") && name.ends_with("__"));
    if !path.split('/').any(is_private) {
        return false;
    }
    let (mut folder, file) = path.rsplit_once('/').unwrap_or((".", path));
    if is_private(file.rsplit_once('.').map_or(file, |(stem, _)| stem)) {
        return true;
    }
    while folder != "." && is_package(&project.join(folder)) {
        if is_private(folder.rsplit_once('/').map_or(folder, |(_, name)| name)) {
            return true;
        }
        folder = parent(folder);
    }
    false
}

fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or(".", |(parent, _)| parent)
}
