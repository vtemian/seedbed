mod exports;
mod header;
mod nodes;
mod region;
mod schedule;
mod seen;
mod stub;
mod visit;

use std::collections::HashSet;

use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::Ast;

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::builtins::is_builtin;
use crate::dialect::Dialect;
use crate::id::{BindingId, NameId, QuotedId, ReferenceId, ScopeId};
use crate::import::Import;
use crate::scope::{Place, ScopeKind};

use nodes::{Kind, Node, Slot};
use seen::Seen;
use visit::Visitor;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Binding(BindingId),
    Implicit,
    Builtin,
    Undefined,
    Starred,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shadow {
    Binding(BindingId),
    Builtin,
}

#[derive(Clone, Copy)]
pub struct Shadowing {
    pub later: BindingId,
    pub earlier: BindingId,
    pub same_scope: bool,
}

#[derive(Clone, Copy)]
pub struct Redeclared {
    pub later: BindingId,
    pub declared_in: NodeId,
    pub range: TextRange,
}

pub struct Exported {
    pub name: String,
    pub range: TextRange,
    pub node: NodeId,
    pub target: Target,
}

pub struct Linear {
    targets: Vec<Target>,
    deferrals: Vec<Option<Place>>,
    outer: Vec<Option<Shadow>>,
    finals: Vec<BindingId>,
    exported: Vec<Exported>,
    declared: HashSet<usize>,
    shadowings: Vec<Shadowing>,
    redeclared: Vec<Redeclared>,
    early: Vec<(BindingId, ReferenceId)>,
    annotation_reads: Vec<(BindingId, ReferenceId)>,
    seen: Seen,
}

impl Linear {
    pub(crate) fn new(model: &Semantic, ast: &Ast) -> Self {
        let dialect = model.dialect;
        let schedule = schedule::schedule(model, ast, dialect.stub);
        let mut visitor = Visitor::new(model, ast, dialect, &schedule);
        let targets = visitor.visit();
        let exported = exports::exported(&mut visitor, ast, &targets);
        let mut linear = Self {
            targets,
            deferrals: Vec::new(),
            outer: vec![None; model.bindings.len()],
            finals: Vec::new(),
            exported,
            declared: HashSet::new(),
            shadowings: Vec::new(),
            redeclared: Vec::new(),
            early: Vec::new(),
            annotation_reads: Vec::new(),
            seen: Seen::new(model.bindings.len(), dialect.minor),
        };
        for (at, node) in visitor.nodes.all().iter().enumerate() {
            linear.record(&visitor, (at, node));
        }
        linear.finish(&mut visitor);
        linear.annotation_reads = std::mem::take(&mut visitor.annotation_reads);
        linear.seen.nodes = visitor.nodes;
        linear.seen.times = visitor.times;
        linear.seen.regions = schedule.regions;
        linear.seen.scopes = schedule.scopes;
        linear.seen.ranks = schedule.ranks;
        linear.deferrals = schedule.deferrals;
        linear
    }

    fn record(&mut self, visitor: &Visitor<'_>, (at, node): (usize, &Node)) {
        let Some(later) = node.binding else {
            return;
        };
        let above = node.previous.map(|at| visitor.nodes.node(at));
        let outer = node.outer.map(|at| visitor.nodes.node(at));
        self.seen.placed[later.at()] = Some(at);
        self.outer[later.at()] = outer.and_then(|outer| match outer.kind {
            Kind::Builtin => Some(Shadow::Builtin),
            Kind::Value
            | Kind::Annotation
            | Kind::Deletion { .. }
            | Kind::HandlerEnd { .. }
            | Kind::Declared { .. }
            | Kind::Synthetic => outer.binding.map(Shadow::Binding),
        });
        if node.is_declared {
            self.declared.insert(visitor.model.binding(later).order);
        }
        if !is_analysed(visitor.model, node) {
            return;
        }
        let same_scope = above.is_some();
        if let Some(earlier) = above.or(outer).and_then(|found| found.binding) {
            self.shadowings.push(Shadowing {
                later,
                earlier,
                same_scope,
            });
        }
        let synthetic = node.previous.and_then(|at| visitor.synthetic.get(&at));
        let is_unread = above.is_some_and(|above| !above.is_used());
        if let Some((declared_in, range)) = synthetic.filter(|_| is_unread) {
            self.redeclared.push(Redeclared {
                later,
                declared_in: *declared_in,
                range: *range,
            });
        }
    }

    fn finish(&mut self, visitor: &mut Visitor<'_>) {
        let currents: Vec<usize> = visitor.nodes.currents().collect();
        for at in currents {
            let node = visitor.nodes.node(at);
            let Slot::Own(scope) = node.key.0 else {
                continue;
            };
            let Some(binding) = node.binding else {
                continue;
            };
            self.finals.push(binding);
            if node.outer.is_some() && visitor.model.scope(scope).kind == ScopeKind::Function {
                self.early
                    .extend(visitor.early_read(at).map(|read| (binding, read)));
            }
        }
        self.finals.sort_unstable();
        self.early.sort_unstable();
    }

    #[must_use]
    pub fn targets(&self) -> &[Target] {
        &self.targets
    }

    #[must_use]
    pub fn target(&self, reference: ReferenceId) -> Target {
        self.targets[reference.at()]
    }

    #[must_use]
    pub fn deferral(&self, reference: ReferenceId) -> Option<Place> {
        self.deferrals[reference.at()]
    }

    #[must_use]
    pub fn previous(&self, binding: BindingId) -> Option<BindingId> {
        let previous = self.seen.node_of(binding)?.previous?;
        self.seen.nodes.node(previous).binding
    }

    #[must_use]
    pub fn is_first(&self, binding: BindingId) -> bool {
        self.seen
            .node_of(binding)
            .is_none_or(|node| node.previous.is_none())
    }

    #[must_use]
    pub fn replaces_a_binding(&self, binding: BindingId) -> bool {
        let previous = self.seen.node_of(binding).and_then(|node| node.previous);
        previous.is_some_and(|at| self.seen.nodes.node(at).kind != Kind::Builtin)
    }

    #[must_use]
    pub fn is_read_besides(&self, scope: ScopeId, name: NameId, start: usize) -> bool {
        self.seen
            .latest_bound(scope, name)
            .is_some_and(|node| node.is_read_besides(start))
    }

    #[must_use]
    pub fn is_read_before(&self, read: ReferenceId, other: ReferenceId) -> bool {
        self.seen.times[read.at()] < self.seen.times[other.at()]
    }

    #[must_use]
    pub fn turn(&self, (model, ast): (&Semantic, &Ast), place: Place) -> usize {
        self.seen.turn(model, model.tree(ast, place), place)
    }

    #[must_use]
    pub fn named(&self, trees: (&Semantic, &Ast), place: Place, name: &str) -> Target {
        self.seen.named(trees, (place, None), name)
    }

    #[must_use]
    pub fn named_after(
        &self,
        trees: (&Semantic, &Ast),
        (place, end): (Place, usize),
        name: &str,
    ) -> Target {
        let start = trees.0.range(trees.1, place).start;
        self.seen
            .named(trees, (place, Some(TextRange { start, end })), name)
    }

    #[must_use]
    pub fn outer(&self, binding: BindingId) -> Option<Shadow> {
        self.outer[binding.at()]
    }

    #[must_use]
    pub fn shadowings(&self) -> &[Shadowing] {
        &self.shadowings
    }

    #[must_use]
    pub fn redeclared(&self) -> &[Redeclared] {
        &self.redeclared
    }

    #[must_use]
    pub fn early_reads(&self) -> &[(BindingId, ReferenceId)] {
        &self.early
    }

    #[must_use]
    pub fn annotation_reads(&self) -> &[(BindingId, ReferenceId)] {
        &self.annotation_reads
    }

    #[must_use]
    pub fn is_used(&self, binding: BindingId) -> bool {
        self.seen.node_of(binding).is_some_and(Node::is_used)
    }

    #[must_use]
    pub fn finals(&self) -> &[BindingId] {
        &self.finals
    }

    #[must_use]
    pub fn exported(&self) -> &[Exported] {
        &self.exported
    }

    #[must_use]
    pub fn is_declared_elsewhere(&self, binding: &Binding) -> bool {
        self.declared.contains(&binding.order)
    }
}

fn is_analysed(model: &Semantic, node: &Node) -> bool {
    let Slot::Own(scope) = node.key.0 else {
        return false;
    };
    match model.scope(scope).kind {
        ScopeKind::Module
        | ScopeKind::Class
        | ScopeKind::Function
        | ScopeKind::Lambda
        | ScopeKind::Comprehension
        | ScopeKind::Generator => true,
        ScopeKind::TypeParameters
        | ScopeKind::TypeVariable
        | ScopeKind::TypeAlias
        | ScopeKind::Annotation => false,
    }
}

pub(crate) fn is_indented(model: &Semantic, quoted: QuotedId) -> bool {
    let mut next = Some(quoted);
    while let Some(id) = next {
        let found = &model.quoted[id.at()];
        if found.annotation.is_indented() {
            return true;
        }
        next = found.place.quoted;
    }
    false
}

fn is_known(name: &str, minor: u32) -> bool {
    match name {
        "_IncompleteInputError" => false,
        "EncodingWarning" | "aiter" | "anext" => minor >= 10,
        "BaseExceptionGroup" | "ExceptionGroup" => minor >= 11,
        "PythonFinalizationError" => minor >= 13,
        "__annotate__" => minor >= 14,
        "__annotations__" | "__builtins__" | "__cached__" | "__file__" | "__warningregistry__" => {
            true
        }
        _ => is_builtin(name),
    }
}

fn is_submodule_of(model: &Semantic, id: BindingId, module: &str) -> bool {
    let BindingKind::Import(import) = model.binding(id).kind else {
        return false;
    };
    let Import::Module { path, renamed } = model.import(import) else {
        return false;
    };
    !renamed && path.contains('.') && path.split('.').next() == module.split('.').next()
}
