use seedbed_python::NodeId;

use crate::id::{BranchId, NameId, QuotedId, ScopeId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeKind {
    Module,
    Class,
    Function,
    Lambda,
    Comprehension,
    Generator,
    TypeParameters,
    TypeVariable,
    TypeAlias,
    Annotation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runs {
    Immediately,
    WhenConsumed,
    Later,
}

impl ScopeKind {
    #[must_use]
    pub fn runs(self) -> Runs {
        match self {
            ScopeKind::Module
            | ScopeKind::Class
            | ScopeKind::Comprehension
            | ScopeKind::TypeParameters => Runs::Immediately,
            ScopeKind::Generator => Runs::WhenConsumed,
            ScopeKind::Function
            | ScopeKind::Lambda
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias
            | ScopeKind::Annotation => Runs::Later,
        }
    }

    pub(crate) fn is_comprehension(self) -> bool {
        matches!(self, ScopeKind::Comprehension | ScopeKind::Generator)
    }

    pub(crate) fn is_type_scope(self) -> bool {
        matches!(
            self,
            ScopeKind::TypeVariable | ScopeKind::TypeAlias | ScopeKind::Annotation
        )
    }

    pub(crate) fn sees_class(self) -> bool {
        self.is_type_scope() || self == ScopeKind::TypeParameters
    }
}

#[derive(Clone, Copy)]
pub struct Place {
    pub quoted: Option<QuotedId>,
    pub node: NodeId,
}

impl Place {
    #[must_use]
    pub fn file(node: NodeId) -> Self {
        Self { quoted: None, node }
    }
}

pub struct Scope {
    pub kind: ScopeKind,
    pub place: Place,
    pub parent: Option<ScopeId>,
    pub(crate) order: usize,
    pub(crate) branch: BranchId,
    pub(crate) private: Option<Private>,
}

#[derive(Clone, Copy)]
pub(crate) struct Private {
    pub(crate) class: NameId,
    pub(crate) parameters_only: bool,
}

pub(crate) struct Ancestors<'model> {
    scopes: &'model [Scope],
    next: Option<ScopeId>,
}

pub(crate) fn ancestors(scopes: &[Scope], from: ScopeId) -> Ancestors<'_> {
    Ancestors {
        scopes,
        next: Some(from),
    }
}

impl<'model> Iterator for Ancestors<'model> {
    type Item = (ScopeId, &'model Scope);

    fn next(&mut self) -> Option<Self::Item> {
        let id = self.next?;
        let scope = &self.scopes[id.at()];
        self.next = scope.parent;
        Some((id, scope))
    }
}
