use std::collections::HashMap;
use std::sync::OnceLock;

use seedbed_python::TextRange;
use seedbed_python_semantic::QualifiedName;

use crate::ruff::bandit_config::Match;
use crate::ruff::bandit_suspicious::Usage;
use crate::ruff::class_bases::Families;
use crate::ruff::seen_module::Moment;

#[derive(Default)]
pub(crate) struct Shared {
    pub(super) suspicious: OnceLock<Vec<(Usage, TextRange)>>,
    pub(super) callees: OnceLock<HashMap<u32, QualifiedName>>,
    pub(super) modules: OnceLock<HashMap<String, Moment>>,
    pub(super) families: Families,
    pub(super) config: OnceLock<Vec<Match>>,
}
