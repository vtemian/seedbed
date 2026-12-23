use seedbed_python::NodeId;

use crate::id::ScopeId;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Import {
    Module {
        path: String,
        renamed: bool,
    },
    Member {
        level: u32,
        module: Option<String>,
        name: String,
    },
}

pub struct StarImport {
    pub level: u32,
    pub module: Option<String>,
    pub node: NodeId,
    pub scope: ScopeId,
}
