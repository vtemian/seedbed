use std::collections::{HashMap, HashSet};
use std::ops::Range;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{
    BindingKind, Import, Place, QualifiedName, QuotedId, Reference, ReferenceKind, Resolution,
    Root, ScopeKind, Semantic, StarImport, SymbolId,
};

use crate::discover::SourceFile;
use crate::index::{DefinitionKind, FileExports};
use crate::module::Module;
use crate::role::Role;
use crate::unread::{UnreadFact, names_unread};
use crate::uses::names_read;

const FEW_BINDINGS: usize = 64;
const MOST_SCANNED: usize = 1 << 17;
const LONGEST_CHAIN: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Origin {
    Known,
    Star,
    StarOrBuiltin,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Target {
    pub(crate) origin: Origin,
    pub(crate) module: Option<String>,
    pub(crate) path: String,
    pub(crate) is_attribute: bool,
}

impl Target {
    fn unknown() -> Self {
        Self {
            origin: Origin::Known,
            module: None,
            path: String::new(),
            is_attribute: false,
        }
    }

    pub(crate) fn attribute_name(&self) -> Option<String> {
        let (_, last) = self.path.rsplit_once('.')?;
        self.is_attribute.then(|| format!(".{last}"))
    }

    fn attribute(&self, name: &str) -> Self {
        let is_unknown = self.path.is_empty() || self.path.starts_with('.');
        let path = if is_unknown { "" } else { &self.path };
        Self {
            path: format!("{path}.{name}"),
            is_attribute: true,
            ..self.clone()
        }
    }
}

pub(crate) struct ImportFact {
    pub(crate) module: String,
    pub(crate) member: Option<String>,
    pub(crate) node: NodeId,
    pub(crate) at_module_level: bool,
}

#[derive(Default)]
pub(crate) struct Bound {
    pub(crate) is_own: bool,
    pub(crate) aliases: Vec<String>,
}

pub(crate) struct DecoratorFact {
    pub(crate) node: NodeId,
    pub(crate) written: Option<String>,
    pub(crate) targets: Vec<Target>,
    pub(crate) is_half: bool,
}

pub(crate) struct BaseFact {
    pub(crate) node: NodeId,
    pub(crate) targets: Vec<Target>,
    pub(crate) is_half: bool,
}

pub(crate) struct DefinitionFact {
    pub(crate) name: String,
    pub(crate) kind: DefinitionKind,
    pub(crate) node: NodeId,
    pub(crate) statements: usize,
    pub(crate) decorators: Vec<DecoratorFact>,
    pub(crate) bases: Vec<BaseFact>,
}

pub(crate) struct CallFact {
    pub(crate) callees: Vec<Target>,
    pub(crate) node: NodeId,
    pub(crate) function: Option<usize>,
    pub(crate) in_case: bool,
}

pub(crate) struct ValueFact {
    pub(crate) node: NodeId,
    pub(crate) target: usize,
}

pub(crate) struct VariableFact {
    pub(crate) name: String,
    pub(crate) node: NodeId,
}

pub struct FileFacts {
    pub(crate) path: String,
    pub(crate) role: Role,
    pub(crate) module: String,
    pub(crate) imports: Vec<ImportFact>,
    pub(crate) stars: Vec<String>,
    pub(crate) exports: Option<FileExports>,
    pub(crate) bound: HashMap<String, Bound>,
    pub(crate) definitions: Vec<DefinitionFact>,
    pub(crate) variables: Vec<VariableFact>,
    pub(crate) values_read: Vec<Target>,
    pub(crate) values: Vec<ValueFact>,
    pub(crate) calls: Vec<CallFact>,
    pub(crate) names: HashSet<String>,
    pub(crate) unread: Vec<UnreadFact>,
    pub(crate) half_read: Vec<Target>,
    pub(crate) is_lost: bool,
}

struct Reader<'file> {
    ast: &'file Ast,
    semantic: &'file Semantic,
    module: Module,
}

#[derive(Clone)]
struct Meant {
    targets: Vec<Target>,
    is_half: bool,
}

struct Reading {
    targets: HashMap<(Option<QuotedId>, u32), Meant>,
    left: usize,
    half: HalfRead,
}

#[derive(Default)]
struct HalfRead {
    names: HashMap<SymbolId, Vec<Target>>,
    paths: HashSet<(SymbolId, Vec<String>)>,
    targets: Vec<Target>,
    is_lost: bool,
}

impl Meant {
    fn whole(targets: Vec<Target>) -> Self {
        Self {
            targets,
            is_half: false,
        }
    }
}

impl Reading {
    fn most(&self) -> usize {
        self.left.max(FEW_BINDINGS)
    }

    fn denoted(&self, tree: &Ast, quoted: Option<QuotedId>, node: NodeId) -> Meant {
        if let Some(meant) = self.targets.get(&(quoted, node.0)) {
            return meant.clone();
        }
        let NodeKind::Expr(Expr::Attribute { attr, .. }) = tree.kind(node) else {
            return Meant::whole(Vec::new());
        };
        let name = tree.identifier(*attr);
        Meant::whole(vec![Target::unknown().attribute(&name)])
    }
}

impl HalfRead {
    fn add(&mut self, id: SymbolId, path: &[String], names: impl FnOnce() -> Vec<Target>) {
        if self.is_lost || !self.paths.insert((id, path.to_vec())) {
            return;
        }
        let names = self.names.entry(id).or_insert_with(names);
        if self.targets.len() + names.len() > MOST_SCANNED {
            self.is_lost = true;
            return;
        }
        self.targets.extend(names.iter().map(|name| {
            let start = name.clone();
            path.iter()
                .fold(start, |target, name| target.attribute(name))
        }));
    }
}

impl FileFacts {
    #[must_use]
    pub fn new(file: &SourceFile, module: Option<Module>, ast: &Ast, semantic: &Semantic) -> Self {
        let reader = Reader {
            ast,
            semantic,
            module: module.unwrap_or_else(|| Module {
                name: file.path.clone(),
                is_package: false,
                is_private: false,
                is_in_package: false,
            }),
        };
        let reading = reader.reading();
        let definitions = reader.definitions(&reading);
        let (values_read, values) = reader.values(&reading);
        let exports = semantic.exports(ast).map(|exports| FileExports {
            names: exports.names.into_iter().map(|one| one.name).collect(),
            complete: exports.complete,
        });
        let names = names_read(ast, semantic);
        Self {
            path: file.path.clone(),
            role: file.role,
            imports: reader.imports(),
            stars: semantic
                .star_imports()
                .filter_map(|star| reader.star(star))
                .collect(),
            exports,
            bound: reader.bound(),
            calls: reader.calls(&reading, &definitions),
            definitions,
            variables: reader.variables(),
            values_read,
            values,
            unread: names_unread(file, ast, &names),
            names,
            half_read: reading.half.targets,
            is_lost: reading.half.is_lost,
            module: reader.module.name,
        }
    }
}

impl Reader<'_> {
    fn star(&self, star: &StarImport) -> Option<String> {
        self.module.resolve(star.level, star.module.as_deref())
    }

    fn imports(&self) -> Vec<ImportFact> {
        let mut found = Vec::new();
        for (_, binding) in self.semantic.bindings() {
            let BindingKind::Import(id) = binding.kind else {
                continue;
            };
            let (module, member) = match self.semantic.import(id) {
                Import::Module { path, .. } => (Some(path.clone()), None),
                Import::Member {
                    level,
                    module,
                    name,
                } => (
                    self.module.resolve(*level, module.as_deref()),
                    Some(name.clone()),
                ),
            };
            found.extend(self.import(module, member, binding.place.node));
        }
        for star in self.semantic.star_imports() {
            found.extend(self.import(self.star(star), None, star.node));
        }
        found
    }

    fn import(
        &self,
        module: Option<String>,
        member: Option<String>,
        node: NodeId,
    ) -> Option<ImportFact> {
        Some(ImportFact {
            module: module?,
            member,
            node: self.ast.enclosing_statement(node).unwrap_or(node),
            at_module_level: self.semantic.runs_on_import(Place::file(node)),
        })
    }

    fn bound(&self) -> HashMap<String, Bound> {
        let mut found: HashMap<String, Bound> = HashMap::new();
        for (_, binding) in self.semantic.bindings() {
            if binding.scope != self.semantic.module_scope()
                || matches!(
                    binding.kind,
                    BindingKind::Declaration | BindingKind::HandlerEnd | BindingKind::Deletion
                )
            {
                continue;
            }
            let name = self.semantic.name(binding.name).to_owned();
            let bound = found.entry(name).or_default();
            let BindingKind::Import(id) = binding.kind else {
                bound.is_own = true;
                continue;
            };
            bound.aliases.extend(self.alias(self.semantic.import(id)));
        }
        found
    }

    fn alias(&self, import: &Import) -> Option<String> {
        match import {
            Import::Module {
                path,
                renamed: true,
            } => Some(path.clone()),
            Import::Module {
                path,
                renamed: false,
            } => path.split('.').next().map(str::to_owned),
            Import::Member {
                level,
                module,
                name,
            } => {
                let module = self.module.resolve(*level, module.as_deref())?;
                Some(format!("{module}.{name}"))
            }
        }
    }

    fn reading(&self) -> Reading {
        let mut found = Reading {
            targets: HashMap::new(),
            left: MOST_SCANNED,
            half: HalfRead::default(),
        };
        for (_, reference) in self.semantic.references() {
            if reference.kind != ReferenceKind::Load {
                continue;
            }
            let meant = self.of_name(reference, &mut found);
            if !meant.targets.is_empty() {
                self.read_chain(reference, meant, &mut found);
            }
        }
        found
    }

    fn read_chain(&self, reference: &Reference, mut meant: Meant, found: &mut Reading) {
        let place = reference.place;
        let tree = self.semantic.tree(self.ast, place);
        let mut node = place.node;
        let mut path = Vec::new();
        loop {
            if meant.is_half
                && let Resolution::Symbol(id) = reference.resolution
            {
                found.half.add(id, &path, || self.every_target(id));
            }
            let next = attribute_of(tree, node);
            let longer = next.as_ref().map(|(_, name)| Meant {
                targets: meant
                    .targets
                    .iter()
                    .map(|one| one.attribute(name))
                    .collect(),
                is_half: meant.is_half,
            });
            found.targets.insert((place.quoted, node.0), meant);
            let (Some((next, name)), Some(longer)) = (next, longer) else {
                return;
            };
            if path.len() == LONGEST_CHAIN {
                found.half.is_lost = true;
                return;
            }
            path.push(name);
            (node, meant) = (next, longer);
        }
    }

    fn every_target(&self, id: SymbolId) -> Vec<Target> {
        let names = self.semantic.every_name(self.ast, id).into_iter();
        names.filter_map(|name| self.absolute(name)).collect()
    }

    fn of_name(&self, reference: &Reference, found: &mut Reading) -> Meant {
        let place = reference.place;
        let origin = match reference.resolution {
            Resolution::StarImport => Origin::Star,
            Resolution::BuiltinOrStar => Origin::StarOrBuiltin,
            Resolution::Symbol(_)
            | Resolution::ClassCell(_)
            | Resolution::ClassAttribute
            | Resolution::ModuleAttribute
            | Resolution::Builtin
            | Resolution::Unresolved => return self.known(place, found),
        };
        let tree = self.semantic.tree(self.ast, place);
        let NodeKind::Expr(Expr::Name { id, .. }) = tree.kind(place.node) else {
            return Meant::whole(Vec::new());
        };
        Meant::whole(vec![Target {
            origin,
            module: Some(self.module.name.clone()),
            path: tree.identifier(*id).into_owned(),
            is_attribute: false,
        }])
    }

    fn known(&self, place: Place, reading: &mut Reading) -> Meant {
        if let Some(name) = self.semantic.qualified_name(self.ast, place) {
            return Meant::whole(self.absolute(name).into_iter().collect());
        }
        let within = self.semantic.names_within(self.ast, place, reading.most());
        if within.scanned > FEW_BINDINGS {
            reading.left = reading.left.saturating_sub(within.scanned);
        }
        let Some(names) = within.names else {
            return Meant {
                targets: vec![Target::unknown()],
                is_half: true,
            };
        };
        let names = names.into_iter().filter_map(|name| self.absolute(name));
        let mut found: Vec<Target> = names.collect();
        if !found.is_empty() {
            found.push(Target::unknown());
        }
        Meant::whole(found)
    }

    fn absolute(&self, name: QualifiedName) -> Option<Target> {
        let (module, path) = match name.root {
            Root::Absolute => (None, name.path),
            Root::Local => (Some(self.module.name.clone()), name.path),
            Root::Relative(level) => (None, self.module.resolve(level, Some(&name.path))?),
        };
        Some(Target {
            origin: Origin::Known,
            module,
            path,
            is_attribute: false,
        })
    }

    fn values(&self, reading: &Reading) -> (Vec<Target>, Vec<ValueFact>) {
        let mut places = values_in(None, self.ast, reading);
        let quoted = self.semantic.quoted();
        let outer: HashMap<QuotedId, Place> = quoted.map(|(id, one)| (id, one.place)).collect();
        for (id, quoted) in self.semantic.quoted() {
            let mut place = quoted.place;
            while let Some(around) = place.quoted.and_then(|id| outer.get(&id)) {
                place = *around;
            }
            let inner = values_in(Some(id), quoted.annotation.ast(), reading);
            places.extend(inner.into_iter().map(|(_, target)| (place.node, target)));
        }
        places.sort_by_key(|(node, _)| self.ast.range(*node).start);
        let mut known: HashMap<Target, usize> = HashMap::new();
        let mut read = Vec::new();
        let mut found = Vec::new();
        for (node, target) in places {
            let next = known.len();
            let at = *known.entry(target).or_insert_with_key(|target| {
                read.push(target.clone());
                next
            });
            found.push(ValueFact { node, target: at });
        }
        (read, found)
    }

    fn variables(&self) -> Vec<VariableFact> {
        let mut found = Vec::new();
        for (_, binding) in self.semantic.bindings() {
            let is_variable = binding.kind.holds_a_value()
                && !matches!(
                    binding.kind,
                    BindingKind::Import(_) | BindingKind::Function | BindingKind::Class
                );
            if binding.scope != self.semantic.module_scope() || !is_variable {
                continue;
            }
            let node = binding.place.node;
            let name = self.semantic.name(binding.name);
            found.push(VariableFact {
                name: format!("{}.{name}", self.module.name),
                node: self.ast.enclosing_statement(node).unwrap_or(node),
            });
        }
        found.sort_by_key(|variable| self.ast.range(variable.node).start);
        found
    }

    fn definitions(&self, reading: &Reading) -> Vec<DefinitionFact> {
        let ast = self.ast;
        let globals = self.declared_global();
        let mut names: HashMap<u32, String> = HashMap::new();
        let mut found = Vec::new();
        for node in ast.of_kinds(&[
            NodeType::FunctionDef,
            NodeType::AsyncFunctionDef,
            NodeType::ClassDef,
        ]) {
            let NodeKind::Stmt(statement) = ast.kind(node) else {
                continue;
            };
            let Some(definition) = Definition::of(statement) else {
                continue;
            };
            let container = if globals.contains(&node.0) {
                format!("{}.", self.module.name)
            } else {
                self.container(node, &names)
            };
            let name = format!("{container}{}", ast.identifier(definition.name));
            names.insert(node.0, name.clone());
            let decorators = ast.list(definition.decorators).iter();
            let bases = definition.bases.map_or(&[][..], |bases| ast.list(bases));
            found.push(DefinitionFact {
                name,
                kind: definition.kind,
                node,
                statements: self.statements(definition.body),
                decorators: decorators
                    .map(|decorator| decorator_fact(ast, *decorator, reading))
                    .collect(),
                bases: bases.iter().map(|base| self.base(*base, reading)).collect(),
            });
        }
        found.sort_by_key(|definition| ast.range(definition.node).start);
        found
    }

    fn declared_global(&self) -> HashSet<u32> {
        let module = self.semantic.module_scope();
        let bindings = self.semantic.bindings().map(|(_, binding)| binding);
        let declared = bindings.filter(|binding| {
            matches!(binding.kind, BindingKind::Class | BindingKind::Function)
                && binding.scope == module
                && binding.written_in != module
        });
        declared.map(|binding| binding.place.node.0).collect()
    }

    fn container(&self, node: NodeId, names: &HashMap<u32, String>) -> String {
        let mut outer = self.ast.parent(node);
        while let Some(parent) = outer {
            if let NodeKind::Stmt(statement) = self.ast.kind(parent)
                && let Some(definition) = Definition::of(statement)
                && let Some(name) = names.get(&parent.0)
            {
                return match definition.kind {
                    DefinitionKind::Class => format!("{name}."),
                    DefinitionKind::Function => format!("{name}.<locals>."),
                };
            }
            outer = self.ast.parent(parent);
        }
        format!("{}.", self.module.name)
    }

    fn statements(&self, body: NodeList) -> usize {
        let is_text = |node: &&NodeId| {
            matches!(self.ast.kind(**node), NodeKind::Stmt(Stmt::Expr { value })
                if matches!(self.ast.constant(*value), Some(Constant::Text(_))))
        };
        let body = self.ast.list(body);
        body.len() - body.iter().filter(is_text).count()
    }

    fn base(&self, base: NodeId, reading: &Reading) -> BaseFact {
        let mut node = base;
        while let NodeKind::Expr(Expr::Subscript { value, .. }) = self.ast.kind(node) {
            node = *value;
        }
        let meant = reading.targets.get(&(None, node.0)).cloned();
        let meant = meant.unwrap_or_else(|| Meant::whole(Vec::new()));
        BaseFact {
            node: base,
            targets: meant.targets,
            is_half: meant.is_half || reading.half.is_lost,
        }
    }

    fn calls(&self, reading: &Reading, definitions: &[DefinitionFact]) -> Vec<CallFact> {
        let ast = self.ast;
        let places = definitions.iter().enumerate();
        let places: HashMap<u32, usize> = places.map(|(at, one)| (one.node.0, at)).collect();
        let arms = self.case_bodies();
        let mut found = Vec::new();
        for node in ast.of_kind(NodeType::Call) {
            let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
                continue;
            };
            let callees = reading.denoted(ast, None, *func).targets;
            if callees.is_empty() {
                continue;
            }
            let start = ast.range(node).start;
            let after = arms.partition_point(|arm| arm.start <= start);
            let arm = after.checked_sub(1).and_then(|at| arms.get(at));
            let function = self.function_around(node);
            found.push(CallFact {
                callees,
                node,
                function: function.and_then(|function| places.get(&function.0).copied()),
                in_case: arm.is_some_and(|arm| arm.contains(&start)),
            });
        }
        found.sort_by_key(|call| ast.range(call.node).start);
        found
    }

    fn function_around(&self, node: NodeId) -> Option<NodeId> {
        let mut next = self.semantic.scope_of(Place::file(node));
        while let Some(id) = next {
            let scope = self.semantic.scope(id);
            if scope.kind == ScopeKind::Function {
                return Some(scope.place.node);
            }
            next = scope.parent;
        }
        None
    }

    fn case_bodies(&self) -> Vec<Range<usize>> {
        let ast = self.ast;
        let mut bodies: Vec<Range<usize>> = Vec::new();
        for node in ast.of_kind(NodeType::MatchCase) {
            if let NodeKind::MatchCase(case) = ast.kind(node)
                && let [first, .., last] | [first @ last] = ast.list(case.body)
            {
                bodies.push(ast.statement_start(*first)..ast.range(*last).end);
            }
        }
        bodies.sort_by_key(|body| body.start);
        let mut merged: Vec<Range<usize>> = Vec::new();
        for body in bodies {
            match merged.last_mut() {
                Some(last) if body.start < last.end => last.end = last.end.max(body.end),
                Some(_) | None => merged.push(body),
            }
        }
        merged
    }
}

struct Definition {
    kind: DefinitionKind,
    name: TextRange,
    body: NodeList,
    decorators: NodeList,
    bases: Option<NodeList>,
}

impl Definition {
    fn of(statement: &Stmt) -> Option<Self> {
        if let Stmt::ClassDef {
            name,
            bases,
            body,
            decorator_list,
            ..
        } = statement
        {
            return Some(Self {
                kind: DefinitionKind::Class,
                name: *name,
                body: *body,
                decorators: *decorator_list,
                bases: Some(*bases),
            });
        }
        if let Stmt::FunctionDef {
            name,
            body,
            decorator_list,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name,
            body,
            decorator_list,
            ..
        } = statement
        {
            return Some(Self {
                kind: DefinitionKind::Function,
                name: *name,
                body: *body,
                decorators: *decorator_list,
                bases: None,
            });
        }
        None
    }
}

fn attribute_of(tree: &Ast, node: NodeId) -> Option<(NodeId, String)> {
    let parent = tree.parent(node)?;
    let NodeKind::Expr(Expr::Attribute { attr, .. }) = tree.kind(parent) else {
        return None;
    };
    Some((parent, tree.identifier(*attr).into_owned()))
}

fn is_loaded(tree: &Ast, node: NodeId) -> bool {
    matches!(
        tree.kind(node),
        NodeKind::Expr(
            Expr::Name {
                ctx: ExprContext::Load,
                ..
            } | Expr::Attribute {
                ctx: ExprContext::Load,
                ..
            }
        )
    )
}

fn is_callee(tree: &Ast, node: NodeId) -> bool {
    let parent = tree.parent(node).map(|parent| tree.kind(parent));
    matches!(parent, Some(NodeKind::Expr(Expr::Call { func, .. })) if func.0 == node.0)
}

fn decorator_fact(ast: &Ast, decorator: NodeId, reading: &Reading) -> DecoratorFact {
    let meant = reading.denoted(ast, None, applied(ast, decorator));
    DecoratorFact {
        node: decorator,
        written: decorator_name(ast, decorator),
        targets: meant.targets,
        is_half: meant.is_half || reading.half.is_lost,
    }
}

fn applied(ast: &Ast, decorator: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(decorator) {
        return *func;
    }
    decorator
}

pub(crate) fn decorator_name(ast: &Ast, decorator: NodeId) -> Option<String> {
    dotted(ast, applied(ast, decorator))
}

fn dotted(ast: &Ast, name: NodeId) -> Option<String> {
    let mut parts = Vec::new();
    let mut node = name;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) {
        parts.push(ast.identifier(*attr));
        node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    parts.push(ast.identifier(*id));
    parts.reverse();
    Some(parts.join("."))
}

fn values_in(quoted: Option<QuotedId>, tree: &Ast, reading: &Reading) -> Vec<(NodeId, Target)> {
    let mut found = Vec::new();
    for node in tree.of_kinds(&[NodeType::Name, NodeType::Attribute]) {
        if is_loaded(tree, node) && !is_callee(tree, node) {
            let targets = reading.denoted(tree, quoted, node).targets.into_iter();
            found.extend(targets.map(|target| (node, target)));
        }
    }
    found
}
