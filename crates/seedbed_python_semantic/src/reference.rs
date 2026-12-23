use seedbed_python::TextRange;

use crate::id::{BindingId, BranchId, NameId, ScopeId, SymbolId};
use crate::scope::Place;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReferenceKind {
    Load,
    Delete,
    Augmented,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resolution {
    Symbol(SymbolId),
    ClassCell(ScopeId),
    ClassAttribute,
    ModuleAttribute,
    Builtin,
    BuiltinOrStar,
    StarImport,
    Unresolved,
}

pub struct Reference {
    pub kind: ReferenceKind,
    pub name: NameId,
    pub range: TextRange,
    pub place: Place,
    pub scope: ScopeId,
    pub resolution: Resolution,
    pub fallback: Option<SymbolId>,
    pub(crate) order: usize,
    pub(crate) branch: BranchId,
}

pub struct Reaching {
    pub bindings: Vec<BindingId>,
    pub may_be_unbound: bool,
}
