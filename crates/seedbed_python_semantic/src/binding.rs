use seedbed_python::{NodeId, TextRange};

use crate::id::{BindingId, BranchId, ImportId, NameId, ReferenceId, ScopeId};
use crate::scope::Place;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingKind {
    Parameter,
    TypeParameter,
    Function,
    Class,
    TypeAlias,
    Import(ImportId),
    Assignment,
    AugmentedAssignment,
    AnnotatedAssignment,
    Declaration,
    NamedExpression,
    For,
    Comprehension,
    With,
    MatchCapture,
    ExceptHandler,
    HandlerEnd,
    Deletion,
}

impl BindingKind {
    #[must_use]
    pub fn unbinds(self) -> bool {
        matches!(self, BindingKind::HandlerEnd | BindingKind::Deletion)
    }

    #[must_use]
    pub fn holds_a_value(self) -> bool {
        !self.unbinds() && self != BindingKind::Declaration
    }
}

pub struct Binding {
    pub kind: BindingKind,
    pub name: NameId,
    pub range: TextRange,
    pub place: Place,
    pub scope: ScopeId,
    pub written_in: ScopeId,
    pub unpacked: bool,
    pub(crate) order: usize,
    pub(crate) branch: BranchId,
}

impl Binding {
    pub(crate) fn is_remote(&self) -> bool {
        self.scope != self.written_in
    }
}

pub struct Symbol {
    pub name: NameId,
    pub scope: ScopeId,
    pub bindings: Vec<BindingId>,
    pub references: Vec<ReferenceId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclarationKind {
    Global,
    Nonlocal,
}

pub struct Declaration {
    pub kind: DeclarationKind,
    pub name: NameId,
    pub range: TextRange,
    pub node: NodeId,
    pub scope: ScopeId,
    pub(crate) order: usize,
}
