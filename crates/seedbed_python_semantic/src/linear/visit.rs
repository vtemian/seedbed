use std::collections::{HashMap, HashSet};

use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::Ast;

use super::header::{Headers, is_conditional};
use super::nodes::{Key, Kind, Nodes, Slot};
use super::schedule::{Event, Schedule};
use super::{Dialect, Target, is_indented, is_known, is_submodule_of};
use crate::Semantic;
use crate::binding::{Binding, BindingKind, Declaration, DeclarationKind};
use crate::id::{BindingId, NameId, ReferenceId, ScopeId};
use crate::import::Import;
use crate::reference::{Reference, ReferenceKind};
use crate::scope::{Scope, ScopeKind, ancestors};

pub(super) struct Read {
    node: usize,
    time: usize,
    reference: ReferenceId,
}

#[derive(Clone, Copy)]
struct Reader {
    id: ReferenceId,
    name: NameId,
    start: usize,
    function: Option<ScopeId>,
    is_forward: bool,
}

pub(super) struct Visitor<'model> {
    pub(super) model: &'model Semantic,
    pub(super) ast: &'model Ast,
    pub(super) dialect: Dialect,
    pub(super) schedule: &'model Schedule,
    pub(super) nodes: Nodes,
    pub(super) synthetic: HashMap<usize, (NodeId, TextRange)>,
    pub(super) reads: HashMap<(ScopeId, NameId), Vec<Read>>,
    pub(super) annotation_reads: Vec<(BindingId, ReferenceId)>,
    pub(super) headers: Option<Headers>,
    pub(super) times: Vec<usize>,
    targets: Vec<Target>,
    unbound: Vec<(ReferenceId, usize)>,
    rebound: HashSet<usize>,
    handled: HashMap<u32, Option<usize>>,
    stars: HashMap<ScopeId, usize>,
    has_cells: bool,
    has_header_names: bool,
}

impl<'model> Visitor<'model> {
    pub(super) fn new(
        model: &'model Semantic,
        ast: &'model Ast,
        dialect: Dialect,
        schedule: &'model Schedule,
    ) -> Self {
        let mut stars = HashMap::new();
        for star in &model.stars {
            let above = ast.range(star.node).start;
            let first = stars.entry(star.scope).or_insert(above);
            *first = above.min(*first);
        }
        Self {
            model,
            ast,
            dialect,
            schedule,
            nodes: Nodes::default(),
            synthetic: HashMap::new(),
            reads: HashMap::new(),
            annotation_reads: Vec::new(),
            headers: None,
            times: vec![0; model.references.len()],
            targets: vec![Target::Implicit; model.references.len()],
            unbound: Vec::new(),
            rebound: HashSet::new(),
            handled: HashMap::new(),
            stars,
            has_cells: false,
            has_header_names: false,
        }
    }

    pub(super) fn visit(&mut self) -> Vec<Target> {
        for event in &self.schedule.events {
            self.nodes.time += 1;
            match *event {
                Event::Open(scope) => self.open(scope),
                Event::Bind(binding) => self.bind(binding),
                Event::Refer(reference) => {
                    self.times[reference.at()] = self.nodes.time;
                    self.refer(reference);
                }
                Event::Declare(at) => self.declare(&self.model.declarations[at]),
            }
        }
        for (reference, node) in &self.unbound {
            if self.rebound.contains(node) {
                self.targets[reference.at()] = Target::Implicit;
            }
        }
        std::mem::take(&mut self.targets)
    }

    fn module(&self, name: NameId) -> Key {
        (Slot::Own(self.model.module_scope()), name)
    }

    pub(super) fn builtin(&mut self, name: NameId) -> Option<usize> {
        let key = self.module(name);
        if let Some(found) = self.nodes.current(key) {
            return (self.nodes.node(found).kind == Kind::Builtin).then_some(found);
        }
        is_known(self.model.name(name), self.dialect.minor)
            .then(|| self.nodes.add(key, Kind::Builtin, None))
    }

    fn open(&mut self, scope: ScopeId) {
        let Some(names) = self.schedule.globals.get(&scope) else {
            return;
        };
        let node = self.model.scope(scope).place.node;
        for (name, range) in names {
            self.builtin(*name);
            let key = self.module(*name);
            let is_bound = self
                .nodes
                .current(key)
                .is_some_and(|found| !self.nodes.node(found).kind.is_unbound());
            if !is_bound {
                let made = self.nodes.add(key, Kind::Synthetic, None);
                self.synthetic.insert(made, (node, *range));
            }
        }
    }

    fn declare(&mut self, declaration: &Declaration) {
        let (scope, name) = (declaration.scope, declaration.name);
        let key = (Slot::Own(scope), name);
        let target = if declaration.kind == DeclarationKind::Global {
            self.builtin(name);
            self.nodes.current(self.module(name))
        } else {
            let owner = self.owner(scope, name);
            if owner.is_none() && self.model.name(name) != "__class__" {
                return;
            }
            if let Some(owner) = owner {
                self.nodes.mark(owner, declaration.range.start);
                self.rebound.insert(owner);
            }
            owner
        };
        self.builtin(name);
        self.nodes.add(key, Kind::Declared { target }, None);
    }

    fn owner(&self, from: ScopeId, name: NameId) -> Option<usize> {
        ancestors(&self.model.scopes, from)
            .skip(1)
            .filter(|(_, scope)| !matches!(scope.kind, ScopeKind::Class | ScopeKind::Module))
            .find_map(|(id, _)| self.innermost(id, name))
    }

    fn innermost(&self, scope: ScopeId, name: NameId) -> Option<usize> {
        let cell = self.has_cells.then_some((Slot::Cell(scope), name));
        cell.and_then(|key| self.nodes.current(key))
            .or_else(|| self.nodes.current((Slot::Own(scope), name)))
    }

    fn bind(&mut self, id: BindingId) {
        let binding = self.model.binding(id);
        let key = (self.slot(binding), binding.name);
        let node = binding.place.node;
        let kind = match binding.kind {
            BindingKind::Declaration => Kind::Annotation,
            BindingKind::Deletion => {
                let tree = self.model.tree(self.ast, binding.place);
                if !is_conditional(tree, node) {
                    self.builtin(binding.name);
                    let start = binding.range.start;
                    self.nodes.add(key, Kind::Deletion { start }, Some(id));
                }
                return;
            }
            BindingKind::ExceptHandler => {
                let prior = self.looked_up(binding.written_in, binding.name);
                self.handled.insert(node.0, prior);
                Kind::Value
            }
            BindingKind::HandlerEnd => Kind::HandlerEnd {
                restored: self.handled.get(&node.0).copied().flatten(),
            },
            BindingKind::Parameter
            | BindingKind::TypeParameter
            | BindingKind::Function
            | BindingKind::Class
            | BindingKind::TypeAlias
            | BindingKind::Import(_)
            | BindingKind::Assignment
            | BindingKind::AugmentedAssignment
            | BindingKind::AnnotatedAssignment
            | BindingKind::NamedExpression
            | BindingKind::For
            | BindingKind::Comprehension
            | BindingKind::With
            | BindingKind::MatchCapture => Kind::Value,
        };
        self.builtin(binding.name);
        let existing = self.nodes.current(key);
        if kind == Kind::Annotation && existing.is_some() {
            return;
        }
        let made = self.nodes.add(key, kind, Some(id));
        self.nodes.inherit(made);
        if existing.is_none() {
            let outer = self.shadowed(binding.written_in, binding.name);
            self.nodes.shade(made, outer);
        }
    }

    fn slot(&mut self, binding: &Binding) -> Slot {
        let scope = self.bound_in(binding.written_in);
        if binding.kind != BindingKind::NamedExpression || binding.place.quoted.is_some() {
            return Slot::Own(scope);
        }
        let mut above = ancestors(&self.model.scopes, scope);
        let is_lambda = self.model.scope(scope).kind == ScopeKind::Lambda;
        if is_lambda && above.any(|(_, scope)| scope.kind == ScopeKind::Class) {
            self.has_cells = true;
            return Slot::Cell(scope);
        }
        if let Some(owner) = self.header(binding.range).filter(|_| !is_lambda) {
            self.has_header_names = true;
            return Slot::Header(owner.0);
        }
        Slot::Own(scope)
    }

    fn bound_in(&self, scope: ScopeId) -> ScopeId {
        let found = self.model.scope(scope);
        let parent = found
            .parent
            .filter(|_| found.kind == ScopeKind::TypeVariable);
        parent.unwrap_or(scope)
    }

    pub(super) fn header(&mut self, range: TextRange) -> Option<NodeId> {
        let headers = self.headers.get_or_insert_with(|| Headers::of(self.ast));
        headers.holding(range)
    }

    fn shadowed(&self, from: ScopeId, name: NameId) -> Option<usize> {
        ancestors(&self.model.scopes, from)
            .skip(1)
            .filter(|(_, scope)| matches!(scope.kind, ScopeKind::Function | ScopeKind::Module))
            .find_map(|(id, _)| self.nodes.current((Slot::Own(id), name)))
    }

    fn looked_up(&mut self, from: ScopeId, name: NameId) -> Option<usize> {
        let mut visible = true;
        for (id, scope) in ancestors(&self.model.scopes, from) {
            let is_seen = scope.kind != ScopeKind::Class || visible;
            visible = visible && scope.kind.sees_class();
            let Some(found) = self.innermost(id, name).filter(|_| is_seen) else {
                continue;
            };
            match self.nodes.node(found).kind {
                Kind::Annotation => {}
                Kind::Deletion { .. } => return None,
                Kind::HandlerEnd { restored } => return restored,
                Kind::Value | Kind::Declared { .. } | Kind::Synthetic | Kind::Builtin => {
                    return Some(found);
                }
            }
        }
        self.builtin(name)
    }

    fn refer(&mut self, id: ReferenceId) {
        let reference = self.model.reference(id);
        let quoted = reference.place.quoted;
        if quoted.is_some_and(|quoted| is_indented(self.model, quoted)) {
            return;
        }
        let is_function = self.model.scope(reference.scope).kind == ScopeKind::Function;
        let is_own = is_function && reference.place.quoted.is_none();
        let mut scopes = ancestors(&self.model.scopes, reference.scope);
        let reader = Reader {
            id,
            name: reference.name,
            start: reference.range.start,
            function: is_own.then_some(reference.scope),
            is_forward: scopes.any(|(_, scope)| scope.kind == ScopeKind::Annotation),
        };
        self.targets[id.at()] = if reference.kind == ReferenceKind::Delete {
            self.deleted(reference)
        } else {
            self.loaded(reference, reader)
        };
    }

    fn deleted(&mut self, reference: &Reference) -> Target {
        self.builtin(reference.name);
        let key = (Slot::Own(reference.scope), reference.name);
        let Some(found) = self.nodes.current(key) else {
            return Target::Undefined;
        };
        self.nodes.mark(found, reference.range.start);
        if self.nodes.node(found).kind.is_unbound() {
            Target::Undefined
        } else {
            self.target(found)
        }
    }

    fn loaded(&mut self, reference: &Reference, reader: Reader) -> Target {
        let name = reference.name;
        if reader.is_forward
            && let Some(found) = self.nodes.current(self.module(name))
            && !self.nodes.node(found).kind.is_unbound()
        {
            self.read(found, reader);
            return self.target(found);
        }
        let is_class_cell = self.model.name(name) == "__class__";
        let (mut visible, mut starred, mut is_inside) = (true, false, false);
        for (index, (id, scope)) in ancestors(&self.model.scopes, reference.scope).enumerate() {
            let is_class = scope.kind == ScopeKind::Class;
            if is_class && is_inside && is_class_cell {
                return Target::Implicit;
            }
            let is_seen = !is_class || visible;
            visible = visible && scope.kind.sees_class();
            is_inside = is_inside || self.has_class_cell(scope);
            if !is_seen {
                continue;
            }
            if let Some(found) = self.found(id, reference) {
                match self.settled(found, reader) {
                    Some(target) => return target,
                    None => continue,
                }
            }
            if index == 0
                && is_class
                && matches!(self.model.name(name), "__module__" | "__qualname__")
            {
                return Target::Implicit;
            }
            starred = starred || self.is_starred(id, reader);
        }
        if let Some(found) = self.builtin(name) {
            self.read(found, reader);
            Target::Builtin
        } else if starred {
            Target::Starred
        } else {
            Target::Undefined
        }
    }

    fn found(&mut self, scope: ScopeId, reference: &Reference) -> Option<usize> {
        let is_plain = self.has_header_names && reference.place.quoted.is_none();
        let owner = is_plain.then(|| self.header(reference.range)).flatten();
        owner
            .filter(|owner| self.encloses(scope, *owner))
            .and_then(|owner| self.nodes.current((Slot::Header(owner.0), reference.name)))
            .or_else(|| self.innermost(scope, reference.name))
    }

    fn encloses(&self, scope: ScopeId, owner: NodeId) -> bool {
        !self.model.scope(scope).kind.is_comprehension()
            && self.model.scope_of(crate::Place::file(owner)) == Some(scope)
    }

    fn has_class_cell(&self, scope: &Scope) -> bool {
        match scope.kind {
            ScopeKind::Function | ScopeKind::Lambda => true,
            ScopeKind::TypeParameters | ScopeKind::Annotation => matches!(
                self.model
                    .tree(self.ast, scope.place)
                    .kind(scope.place.node),
                NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
            ),
            ScopeKind::Module
            | ScopeKind::Class
            | ScopeKind::Comprehension
            | ScopeKind::Generator
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias => false,
        }
    }

    fn is_starred(&self, scope: ScopeId, reader: Reader) -> bool {
        self.stars.get(&scope).is_some_and(|start| {
            *start < reader.start
                || self.schedule.regions[reader.id.at()] != self.schedule.scopes[scope.at()]
        })
    }

    fn settled(&mut self, found: usize, reader: Reader) -> Option<Target> {
        self.read(found, reader);
        let node = self.nodes.node(found);
        if let (Kind::Annotation, Some(binding)) = (node.kind, node.binding) {
            self.annotation_reads.push((binding, reader.id));
        }
        match node.kind {
            Kind::Annotation if self.dialect.stub => Some(self.target(found)),
            Kind::Annotation => {
                let (Slot::Own(scope) | Slot::Cell(scope)) = node.key.0 else {
                    return None;
                };
                let is_local = self.model.scope(scope).kind == ScopeKind::Function;
                if is_local {
                    self.unbound.push((reader.id, found));
                }
                is_local.then_some(Target::Undefined)
            }
            Kind::Deletion { start } => {
                let above = node.previous.filter(|above| {
                    self.dialect.stub
                        && reader.start < start
                        && !self.nodes.node(*above).kind.is_unbound()
                });
                Some(self.reread(above, reader).unwrap_or(Target::Undefined))
            }
            Kind::HandlerEnd { restored } => {
                Some(self.reread(restored, reader).unwrap_or(Target::Undefined))
            }
            Kind::Declared { target } => {
                Some(self.reread(target, reader).unwrap_or(Target::Implicit))
            }
            Kind::Value | Kind::Synthetic | Kind::Builtin => Some(self.target(found)),
        }
    }

    fn reread(&mut self, found: Option<usize>, reader: Reader) -> Option<Target> {
        let found = found?;
        self.read(found, reader);
        Some(self.target(found))
    }

    fn target(&self, found: usize) -> Target {
        self.nodes.node(found).target()
    }

    fn read(&mut self, found: usize, reader: Reader) {
        self.note(found, reader);
        if let Some(submodule) = self.submodule(found, reader.name) {
            self.note(submodule, reader);
        }
    }

    fn note(&mut self, found: usize, reader: Reader) {
        self.nodes.mark(found, reader.start);
        if let Some(function) = reader.function {
            let name = self.nodes.node(found).key.1;
            self.reads.entry((function, name)).or_default().push(Read {
                node: found,
                time: self.nodes.time,
                reference: reader.id,
            });
        }
    }

    fn submodule(&self, found: usize, name: NameId) -> Option<usize> {
        let model = self.model;
        let node = self.nodes.node(found);
        let BindingKind::Import(import) = model.binding(node.binding?).kind else {
            return None;
        };
        let Import::Module { path, renamed } = model.import(import) else {
            return None;
        };
        let last = path.rsplit('.').next().unwrap_or_default();
        if last == model.name(name) || !*renamed && path.contains('.') {
            return None;
        }
        let segment = model.names.find(last)?;
        let other = self.nodes.current((node.key.0, segment))?;
        let binding = self.nodes.node(other).binding?;
        is_submodule_of(model, binding, path).then_some(other)
    }

    pub(super) fn early_read(&mut self, at: usize) -> Option<ReferenceId> {
        let node = self.nodes.node(at);
        let (Slot::Own(scope), name) = node.key else {
            return None;
        };
        let outer = node.outer?;
        for read in self.reads.remove(&(scope, name))? {
            let range = self.model.reference(read.reference).range;
            if self.nodes.holds(outer, read.node, read.time) && self.header(range).is_none() {
                return Some(read.reference);
            }
        }
        None
    }
}
