use crate::config::Config;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Role {
    Production,
    Test,
    Script,
    Migration,
}

impl Role {
    #[must_use]
    pub fn of(config: &Config, path: &str) -> Option<Self> {
        let (_, role) = roots(config)
            .filter(|(root, _)| contains(root, path))
            .max_by_key(|(root, _)| depth(root))?;
        if in_migrations(path) {
            return Some(Self::Migration);
        }
        Some(role)
    }
}

pub(crate) fn roots(config: &Config) -> impl Iterator<Item = (&str, Role)> {
    let listed = [
        (&config.source, Role::Production),
        (&config.tests, Role::Test),
        (&config.scripts, Role::Script),
    ];
    listed
        .into_iter()
        .flat_map(|(roots, role)| roots.iter().map(move |root| (root.as_str(), role)))
}

#[must_use]
pub fn contains(root: &str, path: &str) -> bool {
    root == "."
        || root.is_empty()
        || path
            .strip_prefix(root)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

pub(crate) fn depth(root: &str) -> usize {
    if root == "." {
        return 0;
    }
    root.split('/').count()
}

fn in_migrations(path: &str) -> bool {
    path.rsplit('/')
        .skip(1)
        .any(|folder| folder == "migrations")
}
