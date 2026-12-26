mod aliases;
mod binding;
mod builtins;
mod definition;
mod dialect;
mod exports;
mod expression;
mod flow;
mod forward;
mod generics;
mod id;
mod import;
mod latest;
mod linear;
mod meaning;
mod name;
mod qualified;
mod quoted;
mod reaching;
mod reference;
mod resolve;
mod scope;
mod statement;
mod typed_dict;
mod typing;
mod walk;

use std::collections::HashMap;
use std::sync::OnceLock;

use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Annotation, Ast, Constant};

pub use binding::{Binding, BindingKind, Declaration, DeclarationKind, Symbol};
pub use builtins::is_builtin;
pub use dialect::Dialect;
pub use exports::{Export, Exports};
pub use id::{BindingId, ImportId, NameId, QuotedId, ReferenceId, ScopeId, SymbolId};
pub use import::{Import, StarImport};
pub use linear::{Exported, Linear, Redeclared, Shadow, Shadowing, Target};
pub use qualified::{NamesWithin, QualifiedName, Root};
pub use quoted::Quoted;
pub use reference::{Reaching, Reference, ReferenceKind, Resolution};
pub use scope::{Place, Runs, Scope, ScopeKind};

use aliases::Aliases;
use flow::Flow;
use id::position;
use meaning::Meanings;
use name::Names;
use scope::ancestors;
use typing::Readings;
use walk::Facts;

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
    aliases: OnceLock<Aliases>,
    dialect: Dialect,
    deferred: bool,
    unparsed: Vec<Unparsed>,
    linear: OnceLock<Linear>,
}

pub struct Unparsed {
    pub place: Place,
    pub range: TextRange,
}

impl Semantic {
    #[must_use]
    pub fn new(ast: &Ast, dialect: Dialect) -> Self {
        let deferred = dialect.defers_annotations() || defers_annotations(ast);
        let model = resolve::resolve(walk::walk(ast, deferred, &Readings::default()), dialect);
        let readings = Readings::of(&model, ast);
        let model = if readings.differs() {
            resolve::resolve(walk::walk(ast, deferred, &readings), dialect)
        } else {
            model
        };
        Self { deferred, ..model }
    }

    #[must_use]
    pub fn defers_annotations(&self) -> bool {
        self.deferred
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
    pub fn imports_member(&self, local: &str, modules: &[&str], member: &str) -> bool {
        let aliases = self.aliases.get_or_init(|| Aliases::of(self));
        aliases.holds(local, modules, member)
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
    pub fn in_type_definition(&self, place: Place) -> bool {
        self.facts(place).is_some_and(|facts| facts.names_types)
    }

    fn in_literal(&self, place: Place) -> bool {
        self.facts(place).is_some_and(|facts| facts.in_literal)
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

    #[must_use]
    pub fn imported_name(&self, id: ImportId) -> QualifiedName {
        qualified::of_import(self, id)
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
    pub fn forward_texts(&self, ast: &Ast) -> Vec<Annotation> {
        forward::texts(self, ast)
    }

    #[must_use]
    pub fn quoted_annotation(&self, id: QuotedId) -> &Quoted {
        &self.quoted[id.at()]
    }

    #[must_use]
    pub fn quoted_root(&self, quoted: QuotedId) -> NodeId {
        let mut place = self.quoted[quoted.at()].place;
        while let Some(outer) = place.quoted {
            place = self.quoted[outer.at()].place;
        }
        place.node
    }

    #[must_use]
    pub fn reported_range(&self, quoted: QuotedId, node: NodeId) -> TextRange {
        let range = self.quoted[quoted.at()].annotation.ast().range(node);
        quoted::reported_range(&self.quoted, quoted, range)
    }

    #[must_use]
    pub fn is_in_indented(&self, place: Place) -> bool {
        place
            .quoted
            .is_some_and(|quoted| linear::is_indented(self, quoted))
    }

    #[must_use]
    pub fn verbatim_range(&self, quoted: QuotedId, range: TextRange) -> Option<TextRange> {
        quoted::verbatim_range(&self.quoted, quoted, range)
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
        qualified::only(self, ast, place)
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
    pub fn names_within(&self, ast: &Ast, place: Place, most: usize) -> NamesWithin {
        qualified::names_within(self, ast, place, most)
    }

    #[must_use]
    pub fn every_name(&self, ast: &Ast, symbol: SymbolId) -> Vec<QualifiedName> {
        meaning::every_name(self, ast, symbol)
    }

    #[must_use]
    pub fn closest_bindings(&self, reference: &Reference) -> Vec<BindingId> {
        let Resolution::Symbol(symbol) = reference.resolution else {
            return Vec::new();
        };
        reaching::close(self, symbol, reference, reaching::ENOUGH)
    }

    #[must_use]
    pub fn may_name(&self, ast: &Ast, place: Place, paths: &[&str]) -> bool {
        qualified::may_name(self, ast, place, paths)
    }

    #[must_use]
    pub fn exports(&self, ast: &Ast) -> Option<Exports> {
        exports::exports(self, ast)
    }

    pub fn unparsed(&self) -> impl Iterator<Item = &Unparsed> + '_ {
        self.unparsed.iter()
    }

    #[must_use]
    pub fn linear(&self, ast: &Ast) -> &Linear {
        self.linear.get_or_init(|| Linear::new(self, ast))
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
                NodeKind::Alias(alias) if ast.identifier(alias.name) == "annotations"
            )
        })
}
