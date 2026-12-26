use std::collections::HashMap;
use std::sync::OnceLock;

use seedbed_python::TextRange;
use seedbed_python_semantic::QualifiedName;

use crate::ruff::bandit_config::Match;
use crate::ruff::bandit_suspicious::Usage;

#[derive(Default)]
pub(crate) struct Shared {
    pub(super) suspicious: OnceLock<Vec<(Usage, TextRange)>>,
    pub(super) callees: OnceLock<HashMap<u32, QualifiedName>>,
    pub(super) config: OnceLock<Vec<Match>>,
}
