use crate::config::Config;
use crate::pattern::PathPattern;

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
            .filter_map(|(root, role)| {
                let depth = root.matched_depths(path).last()?;
                Some(((depth, !root.is_pattern(), role.precedence()), role))
            })
            .max_by_key(|(rank, _)| *rank)?;
        if in_migrations(path) {
            return Some(Self::Migration);
        }
        Some(role)
    }

    fn precedence(self) -> u8 {
        match self {
            Self::Production => 0,
            Self::Script => 1,
            Self::Test => 2,
            Self::Migration => 3,
        }
    }
}

pub(crate) fn roots(config: &Config) -> impl Iterator<Item = (&PathPattern, Role)> {
    let listed = [
        (&config.source, Role::Production),
        (&config.tests, Role::Test),
        (&config.scripts, Role::Script),
    ];
    listed
        .into_iter()
        .flat_map(|(roots, role)| roots.iter().map(move |root| (root, role)))
}

#[must_use]
pub fn contains(root: &str, path: &str) -> bool {
    root == "."
        || root.is_empty()
        || path
            .strip_prefix(root)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

fn in_migrations(path: &str) -> bool {
    path.rsplit('/')
        .skip(1)
        .any(|folder| folder == "migrations")
}
