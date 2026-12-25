mod binding;
mod builtins;
mod definition;
mod exports;
mod expression;
mod flow;
mod generics;
mod id;
mod import;
mod meaning;
mod name;
mod qualified;
mod quoted;
mod reaching;
mod reference;
mod resolve;
mod scope;
mod statement;
mod typing;
mod walk;

use std::collections::HashMap;

use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant};

pub use binding::{Binding, BindingKind, Declaration, DeclarationKind, Symbol};
pub use builtins::is_builtin;
pub use exports::{Export, Exports};
pub use id::{BindingId, ImportId, NameId, QuotedId, ReferenceId, ScopeId, SymbolId};
pub use import::{Import, StarImport};
pub use qualified::{QualifiedName, Root};
pub use quoted::Quoted;
pub use reference::{Reaching, Reference, ReferenceKind, Resolution};
pub use scope::{Place, Runs, Scope, ScopeKind};

use flow::Flow;
use id::position;
use meaning::Meanings;
use name::Names;
use scope::ancestors;
use typing::TypeArguments;
use walk::Facts;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Annotations {
    Evaluated,
    Deferred,
}

pub struct Semantic {
    names: Names,
    flow: Flow,
    scopes: Vec<Scope>,
    symbols: Vec<Symbol>,
    named: HashMap<(ScopeId, NameId), SymbolId>,
    remote: HashMap<SymbolId, Vec<BindingId>>,
    bindings: Vec<Binding>,
    references: Vec<Reference>,
    declarations: Vec<Declaration>,
    imports: Vec<Import>,
    stars: Vec<StarImport>,
    quoted: Vec<Quoted>,
    trees: Vec<Vec<Facts>>,
    meanings: Meanings,
}

impl Semantic {
    #[must_use]
    pub fn new(ast: &Ast, annotations: Annotations) -> Self {
        let deferred = annotations == Annotations::Deferred || defers_annotations(ast);
        let model = resolve::resolve(walk::walk(ast, deferred, &TypeArguments::default()));
        let types = TypeArguments::of(&model, ast, annotations);
        if types.is_empty() {
            return model;
        }
        resolve::resolve(walk::walk(ast, deferred, &types))
    }

    #[must_use]
    pub fn name(&self, id: NameId) -> &str {
        self.names.text(id)
    }

    #[must_use]
    pub fn module_scope(&self) -> ScopeId {
        ScopeId::new(0)
    }

    #[must_use]
    pub fn scope(&self, id: ScopeId) -> &Scope {
        &self.scopes[id.at()]
    }

    pub fn scopes(&self) -> impl Iterator<Item = (ScopeId, &Scope)> + '_ {
        let ids = (0..).map(ScopeId::new);
        ids.zip(&self.scopes)
    }

    #[must_use]
    pub fn scope_of(&self, place: Place) -> Option<ScopeId> {
        self.facts(place)?.scope
    }

    #[must_use]
    pub fn runs_on_import(&self, place: Place) -> bool {
        self.scope_of(place).is_some_and(|scope| {
            ancestors(&self.scopes, scope).all(|(_, scope)| scope.kind.runs() != Runs::Later)
        })
    }

    #[must_use]
    pub fn symbol(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id.at()]
    }

    pub fn symbols(&self) -> impl Iterator<Item = (SymbolId, &Symbol)> + '_ {
        let ids = (0..).map(SymbolId::new);
        ids.zip(&self.symbols)
    }

    #[must_use]
    pub fn symbol_named(&self, scope: ScopeId, name: &str) -> Option<SymbolId> {
        let name = self.names.find(name)?;
        self.named.get(&(scope, name)).copied()
    }

    #[must_use]
    pub fn binding(&self, id: BindingId) -> &Binding {
        &self.bindings[id.at()]
    }

    pub fn bindings(&self) -> impl Iterator<Item = (BindingId, &Binding)> + '_ {
        let ids = (0..).map(BindingId::new);
        ids.zip(&self.bindings)
    }

    #[must_use]
    pub fn exclusive(&self, left: BindingId, right: BindingId) -> bool {
        let (left, right) = (self.binding(left), self.binding(right));
        let fork = self.flow.fork(left.branch, right.branch);
        fork.is_some_and(|fork| self.flow.excludes(&fork))
    }

    #[must_use]
    pub fn reference(&self, id: ReferenceId) -> &Reference {
        &self.references[id.at()]
    }

    pub fn references(&self) -> impl Iterator<Item = (ReferenceId, &Reference)> + '_ {
        let ids = (0..).map(ReferenceId::new);
        ids.zip(&self.references)
    }

    #[must_use]
    pub fn reference_at(&self, place: Place) -> Option<ReferenceId> {
        self.facts(place)?.reference
    }

    #[must_use]
    pub fn reaching(&self, reference: &Reference) -> Reaching {
        match reference.resolution {
            Resolution::Symbol(symbol) => reaching::reaching(self, symbol, reference),
            Resolution::ClassCell(_)
            | Resolution::ClassAttribute
            | Resolution::ModuleAttribute
            | Resolution::Builtin
            | Resolution::BuiltinOrStar
            | Resolution::StarImport
            | Resolution::Unresolved => Reaching {
                bindings: Vec::new(),
                may_be_unbound: false,
            },
        }
    }

    pub fn declarations(&self) -> impl Iterator<Item = &Declaration> + '_ {
        self.declarations.iter()
    }

    #[must_use]
    pub fn import(&self, id: ImportId) -> &Import {
        &self.imports[id.at()]
    }

    pub fn star_imports(&self) -> impl Iterator<Item = &StarImport> + '_ {
        self.stars.iter()
    }

    pub fn quoted(&self) -> impl Iterator<Item = (QuotedId, &Quoted)> + '_ {
        let ids = (0..).map(QuotedId::new);
        ids.zip(&self.quoted)
    }

    #[must_use]
    pub fn quoted_annotation(&self, id: QuotedId) -> &Quoted {
        &self.quoted[id.at()]
    }

    #[must_use]
    pub fn reported_range(&self, quoted: QuotedId, node: NodeId) -> TextRange {
        let range = self.quoted[quoted.at()].annotation.ast().range(node);
        quoted::reported_range(&self.quoted, quoted, range)
    }

    #[must_use]
    pub fn range(&self, ast: &Ast, place: Place) -> TextRange {
        let range = self.tree(ast, place).range(place.node);
        quoted::file_range(&self.quoted, place.quoted, range)
    }

    #[must_use]
    pub fn tree<'model>(&'model self, ast: &'model Ast, place: Place) -> &'model Ast {
        place
            .quoted
            .map_or(ast, |id| self.quoted[id.at()].annotation.ast())
    }

    #[must_use]
    pub fn qualified_name(&self, ast: &Ast, place: Place) -> Option<QualifiedName> {
        qualified::named(self, ast, place).only()
    }

    #[must_use]
    pub fn callee(&self, ast: &Ast, call: NodeId) -> Option<&QualifiedName> {
        self.meanings.callee(self, ast, call)
    }

    #[must_use]
    pub fn qualified_names(&self, ast: &Ast, place: Place) -> Vec<QualifiedName> {
        qualified::named(self, ast, place).every()
    }

    #[must_use]
    pub fn may_name(&self, ast: &Ast, place: Place, paths: &[&str]) -> bool {
        qualified::may_name(self, ast, place, paths)
    }

    #[must_use]
    pub fn exports(&self, ast: &Ast) -> Option<Exports> {
        exports::exports(self, ast)
    }

    fn facts(&self, place: Place) -> Option<&Facts> {
        let tree = place.quoted.map_or(0, |id| id.at() + 1);
        self.trees.get(tree)?.get(position(place.node.0))
    }
}

fn defers_annotations(ast: &Ast) -> bool {
    for statement in ast.children(ast.root()) {
        if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement)
            && is_text(ast, *value)
        {
            continue;
        }
        if !matches!(ast.kind(statement), NodeKind::Stmt(Stmt::ImportFrom { .. })) {
            return false;
        }
        if imports_annotations(ast, statement) {
            return true;
        }
    }
    false
}

fn is_text(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.constant(node), Some(Constant::Text(_)))
}

fn imports_annotations(ast: &Ast, statement: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(module),
        ..
    }) = ast.kind(statement)
    else {
        return false;
    };
    ast.identifier(*module) == "__future__"
        && ast.children(statement).any(|alias| {
            matches!(
                ast.kind(alias),
                NodeKind::Alias(alias) if ast.text(alias.name) == "annotations"
            )
        })
}
