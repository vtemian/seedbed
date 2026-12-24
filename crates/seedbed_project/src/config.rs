use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::path::Path;

use toml::de::DeTable;

use crate::discover::{excludes, excludes_something};
use crate::error::ProjectError;
use crate::files::read_text;
use crate::pattern::PathPattern;

mod table;
mod version;

use table::{Table, line_of};
use version::{Specifier, specifier};

pub use version::PythonVersion;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Owners {
    pub sql: Vec<PathPattern>,
    pub processes: Vec<PathPattern>,
    pub shared: Vec<PathPattern>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContractKind {
    Layers {
        layers: Vec<String>,
        containers: Vec<String>,
    },
    Independence {
        modules: Vec<String>,
    },
    Forbidden {
        source_modules: Vec<String>,
        forbidden_modules: Vec<String>,
        allow_indirect_imports: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub name: String,
    pub kind: ContractKind,
    pub ignore_imports: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub source: Vec<PathPattern>,
    pub tests: Vec<PathPattern>,
    pub scripts: Vec<PathPattern>,
    pub exclude: Vec<String>,
    pub owners: Owners,
    pub contracts: Vec<Contract>,
    pub allow: BTreeMap<String, BTreeMap<String, String>>,
    pub records: Vec<String>,
    pub config_class: Option<String>,
    pub stripped_env: Option<String>,
    pub target: Option<PythonVersion>,
}

impl Config {
    pub fn load(project: &Path) -> Result<Self, ProjectError> {
        let path = project.join("pyproject.toml");
        match read_text(&path) {
            Ok(text) => Self::parse(&text),
            Err(error) if error.kind() == ErrorKind::NotFound => {
                Err(ProjectError::MissingPyproject { path })
            }
            Err(error) => Err(ProjectError::Unreadable {
                path,
                reason: error.to_string(),
            }),
        }
    }

    #[must_use]
    pub fn excludes(&self, path: &str, is_folder: bool) -> bool {
        excludes(&self.exclude, path, is_folder)
    }

    pub fn parse(text: &str) -> Result<Self, ProjectError> {
        let parsed = DeTable::parse(text).map_err(|error| ProjectError::Syntax {
            line: line_of(text, error.span().map_or(0, |span| span.start)),
            reason: error.message().to_owned(),
        })?;
        let document = Table::document(text, parsed.get_ref());
        let Some(tool) = document.table("tool")? else {
            return Err(ProjectError::MissingTable);
        };
        let Some(seedbed) = tool.table("seedbed")? else {
            return Err(ProjectError::MissingTable);
        };
        seedbed.allow_only(&[
            "source",
            "tests",
            "scripts",
            "exclude",
            "owners",
            "imports",
            "allow",
            "records",
            "config_class",
            "stripped_env",
        ])?;
        let config = Self {
            source: paths(&seedbed, "source")?,
            tests: paths(&seedbed, "tests")?,
            scripts: paths(&seedbed, "scripts")?,
            exclude: exclude(&seedbed)?,
            owners: owners(&seedbed)?,
            contracts: contracts(&seedbed)?,
            allow: allow(&seedbed)?,
            records: records(&seedbed)?,
            config_class: dotted(&seedbed, "config_class")?,
            stripped_env: dotted(&seedbed, "stripped_env")?,
            target: target(&document)?,
        };
        config.check_roots()?;
        Ok(config)
    }

    fn check_roots(&self) -> Result<(), ProjectError> {
        let mut roots: Vec<&str> = self
            .source
            .iter()
            .chain(&self.tests)
            .chain(&self.scripts)
            .map(PathPattern::as_str)
            .collect();
        if roots.is_empty() {
            return Err(ProjectError::NoRoots);
        }
        roots.sort_unstable();
        let repeated = roots
            .iter()
            .zip(roots.iter().skip(1))
            .find(|(root, next)| root == next);
        match repeated {
            Some((root, _)) => Err(ProjectError::RepeatedRoot {
                root: (*root).to_owned(),
            }),
            None => Ok(()),
        }
    }
}

fn paths(table: &Table<'_>, key: &str) -> Result<Vec<PathPattern>, ProjectError> {
    let listed = table.strings(key)?.unwrap_or_default();
    listed
        .iter()
        .map(|entry| {
            PathPattern::new(entry).ok_or_else(|| table.invalid(key, entry, refusal(entry)))
        })
        .collect()
}

fn refusal(entry: &str) -> &'static str {
    if entry.contains(['*', '?']) {
        return "is not a pattern of paths inside the project";
    }
    "is not a path inside the project"
}

fn exclude(seedbed: &Table<'_>) -> Result<Vec<String>, ProjectError> {
    let patterns = seedbed.strings("exclude")?.unwrap_or_default();
    patterns
        .iter()
        .map(|pattern| {
            exclude_pattern(pattern).ok_or_else(|| {
                seedbed.invalid("exclude", pattern, "is not a pattern that excludes files")
            })
        })
        .collect()
}

fn exclude_pattern(pattern: &str) -> Option<String> {
    let mut rest = pattern;
    while let Some(after) = rest.strip_prefix("./") {
        rest = after.trim_start_matches('/');
    }
    let dotted = rest.split('/').any(|part| part == "." || part == "..");
    if rest.is_empty() || dotted || rest.contains('\\') {
        return None;
    }
    let anchored = if rest == pattern {
        pattern.to_owned()
    } else {
        format!("/{rest}")
    };
    excludes_something(&anchored).then_some(anchored)
}

fn owners(seedbed: &Table<'_>) -> Result<Owners, ProjectError> {
    let Some(table) = seedbed.table("owners")? else {
        return Ok(Owners::default());
    };
    table.allow_only(&["sql", "processes", "shared"])?;
    Ok(Owners {
        sql: paths(&table, "sql")?,
        processes: paths(&table, "processes")?,
        shared: paths(&table, "shared")?,
    })
}

fn contracts(seedbed: &Table<'_>) -> Result<Vec<Contract>, ProjectError> {
    let Some(imports) = seedbed.table("imports")? else {
        return Ok(Vec::new());
    };
    imports.allow_only(&["contracts"])?;
    imports.tables("contracts")?.iter().map(contract).collect()
}

fn contract(table: &Table<'_>) -> Result<Contract, ProjectError> {
    let name = table.required("name", table.string("name")?)?;
    let kind = table.required("type", table.string("type")?)?;
    let kind = match kind.as_str() {
        "layers" => layers(table)?,
        "independence" => independence(table)?,
        "forbidden" => forbidden(table)?,
        other => {
            return Err(table.invalid(
                "type",
                other,
                "is not one of layers, independence, forbidden",
            ));
        }
    };
    Ok(Contract {
        name,
        kind,
        ignore_imports: table.strings("ignore_imports")?.unwrap_or_default(),
    })
}

fn layers(table: &Table<'_>) -> Result<ContractKind, ProjectError> {
    table.allow_only(&["name", "type", "ignore_imports", "layers", "containers"])?;
    Ok(ContractKind::Layers {
        layers: table.required("layers", table.strings("layers")?)?,
        containers: table.strings("containers")?.unwrap_or_default(),
    })
}

fn independence(table: &Table<'_>) -> Result<ContractKind, ProjectError> {
    table.allow_only(&["name", "type", "ignore_imports", "modules"])?;
    Ok(ContractKind::Independence {
        modules: table.required("modules", table.strings("modules")?)?,
    })
}

fn forbidden(table: &Table<'_>) -> Result<ContractKind, ProjectError> {
    table.allow_only(&[
        "name",
        "type",
        "ignore_imports",
        "source_modules",
        "forbidden_modules",
        "allow_indirect_imports",
    ])?;
    Ok(ContractKind::Forbidden {
        source_modules: table.required("source_modules", table.strings("source_modules")?)?,
        forbidden_modules: table
            .required("forbidden_modules", table.strings("forbidden_modules")?)?,
        allow_indirect_imports: table.boolean("allow_indirect_imports")?.unwrap_or(false),
    })
}

fn records(seedbed: &Table<'_>) -> Result<Vec<String>, ProjectError> {
    let listed = seedbed.strings("records")?.unwrap_or_default();
    match listed.iter().find(|name| !is_identifier(name)) {
        Some(name) => Err(seedbed.invalid("records", name, "is not a Python name")),
        None => Ok(listed),
    }
}

fn dotted(seedbed: &Table<'_>, key: &str) -> Result<Option<String>, ProjectError> {
    let Some(name) = seedbed.string(key)? else {
        return Ok(None);
    };
    if name.split('.').all(is_identifier) {
        return Ok(Some(name));
    }
    Err(seedbed.invalid(key, &name, "is not a dotted Python name"))
}

fn is_identifier(name: &str) -> bool {
    let mut characters = name.chars();
    let starts = characters
        .next()
        .is_some_and(|first| first.is_alphabetic() || first == '_');
    starts && characters.all(|next| next.is_alphanumeric() || next == '_')
}

fn allow(seedbed: &Table<'_>) -> Result<BTreeMap<String, BTreeMap<String, String>>, ProjectError> {
    let Some(table) = seedbed.table("allow")? else {
        return Ok(BTreeMap::new());
    };
    table
        .entries()
        .map(|entry| Ok((entry.key.to_owned(), reasons(&table.table_of(&entry)?)?)))
        .collect()
}

fn reasons(rule: &Table<'_>) -> Result<BTreeMap<String, String>, ProjectError> {
    rule.entries()
        .map(|entry| Ok((entry.key.to_owned(), rule.text_of(&entry)?)))
        .collect()
}

fn target(document: &Table<'_>) -> Result<Option<PythonVersion>, ProjectError> {
    let Some(project) = document.table("project")? else {
        return Ok(None);
    };
    let Some(requires) = project.string("requires-python")? else {
        return Ok(None);
    };
    match specifier(&requires) {
        Specifier::From(version) => Ok(Some(version)),
        Specifier::Unbounded => Ok(None),
        Specifier::Invalid => {
            Err(project.invalid("requires-python", &requires, "is not a version specifier"))
        }
    }
}
