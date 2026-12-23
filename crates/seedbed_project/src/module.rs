use std::path::Path;

use crate::config::Config;
use crate::role::{Role, contains, depth, roots};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub is_package: bool,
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
    path: String,
    import_folder: String,
    is_source: bool,
}

#[derive(Clone, Debug)]
pub struct ModuleRoots {
    roots: Vec<ModuleRoot>,
}

impl ModuleRoots {
    #[must_use]
    pub fn new(project: &Path, config: &Config) -> Self {
        let mut roots: Vec<ModuleRoot> = roots(config)
            .map(|(root, role)| ModuleRoot {
                path: root.to_owned(),
                import_folder: import_folder(project, root).to_owned(),
                is_source: role == Role::Production,
            })
            .collect();
        roots.sort_by_key(|root| depth(&root.path));
        Self { roots }
    }

    #[must_use]
    pub fn module_of(&self, path: &str) -> Option<Module> {
        let root = self.naming_root(path)?;
        let inside = match root.import_folder.as_str() {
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
        })
    }

    fn naming_root(&self, path: &str) -> Option<&ModuleRoot> {
        let mut containing = self.roots.iter().filter(|root| contains(&root.path, path));
        containing
            .clone()
            .rfind(|root| root.is_source)
            .or_else(|| containing.next())
    }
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

fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or(".", |(parent, _)| parent)
}
