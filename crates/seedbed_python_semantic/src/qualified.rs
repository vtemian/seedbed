use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::id::{ImportId, ScopeId, SymbolId};
use crate::import::Import;
use crate::meaning::{add_reached, is_ever};
use crate::reaching::ENOUGH;
use crate::reference::{Reference, Resolution};
use crate::resolve::of_module;
use crate::scope::{Place, ScopeKind, ancestors};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Root {
    Absolute,
    Relative(u32),
    Local,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct QualifiedName {
    pub root: Root,
    pub path: String,
}

impl QualifiedName {
    #[must_use]
    pub fn is(&self, path: &str) -> bool {
        self.root == Root::Absolute && self.path == path
    }

    pub(crate) fn absolute(path: String) -> Self {
        Self {
            root: Root::Absolute,
            path,
        }
    }

    fn local(path: String) -> Self {
        Self {
            root: Root::Local,
            path,
        }
    }
}

#[derive(Default)]
pub(crate) struct Named<'model> {
    names: Vec<Cow<'model, QualifiedName>>,
    attributes: Vec<Cow<'model, str>>,
    is_unsure: bool,
    enough: Option<usize>,
    most: Option<usize>,
    scanned: usize,
    is_cut: bool,
}

pub struct NamesWithin {
    pub names: Option<Vec<QualifiedName>>,
    pub scanned: usize,
}

impl<'model> Named<'model> {
    pub(crate) fn add(&mut self, name: Option<Cow<'model, QualifiedName>>) {
        match name {
            Some(name) if !self.names.contains(&name) => self.names.push(name),
            Some(_) => {}
            None => self.is_unsure = true,
        }
    }

    pub(crate) fn add_distinct(&mut self, names: Vec<&'model Option<QualifiedName>>) {
        let is_first = self.is_empty();
        for name in names {
            match name {
                Some(name) if is_first => self.names.push(Cow::Borrowed(name)),
                Some(_) | None => self.add(name.as_ref().map(Cow::Borrowed)),
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    pub(crate) fn enough(&self) -> Option<usize> {
        self.enough
    }

    pub(crate) fn left(&self) -> Option<usize> {
        self.most.map(|most| most.saturating_sub(self.scanned))
    }

    pub(crate) fn scan(&mut self, scanned: usize, is_cut: bool) {
        self.scanned += scanned;
        self.is_cut |= is_cut;
    }

    fn is_mixed(&self) -> bool {
        self.is_unsure || self.names.len() > 1
    }

    pub(crate) fn only(self) -> Option<QualifiedName> {
        let is_one = !self.is_unsure && self.names.len() == 1;
        is_one.then(|| self.every().pop())?
    }

    pub(crate) fn every(self) -> Vec<QualifiedName> {
        let Self {
            names, attributes, ..
        } = self;
        let named = names.into_iter().map(|name| {
            let mut name = name.into_owned();
            for attribute in attributes.iter().rev() {
                name.path.push('.');
                name.path.push_str(attribute);
            }
            name
        });
        named.collect()
    }

    fn add_builtin(&mut self, name: &str) {
        let path = format!("builtins.{name}");
        self.add(Some(Cow::Owned(QualifiedName::absolute(path))));
    }

    fn holds(&self, path: &str) -> bool {
        let of_head = without(path, &self.attributes);
        of_head.is_some_and(|path| self.names.iter().any(|name| name.is(path)))
    }
}

fn without<'path>(path: &'path str, attributes: &[Cow<'_, str>]) -> Option<&'path str> {
    let mut rest = path;
    for attribute in attributes {
        rest = rest.strip_suffix(attribute.as_ref())?.strip_suffix('.')?;
    }
    Some(rest)
}

fn is_never(model: &Semantic, ast: &Ast, place: Place, paths: &[&str]) -> bool {
    let tree = model.tree(ast, place);
    let node = head(tree, place.node);
    let reference = model.reference_at(Place { node, ..place });
    let resolution = reference.map(|id| model.reference(id).resolution);
    let Some(Resolution::Symbol(symbol)) = resolution else {
        return false;
    };
    let attributes = attributes(tree, place.node);
    let of_head: Vec<&str> = paths
        .iter()
        .filter_map(|path| without(path, &attributes))
        .collect();
    !is_ever(model, ast, symbol, &of_head)
}

fn attributes(tree: &Ast, node: NodeId) -> Vec<Cow<'_, str>> {
    let mut found = Vec::new();
    let mut node = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = tree.kind(node) {
        found.push(tree.identifier(*attr));
        node = *value;
    }
    found
}

pub(crate) fn may_name(model: &Semantic, ast: &Ast, place: Place, paths: &[&str]) -> bool {
    if is_never(model, ast, place, paths) {
        return false;
    }
    let named = named(model, ast, place);
    if paths.iter().any(|path| named.holds(path)) {
        return true;
    }
    let tree = model.tree(ast, place);
    let NodeKind::Expr(Expr::Name { id, .. }) = tree.kind(place.node) else {
        return false;
    };
    let unbound = model.reference_at(place).is_some_and(|reference| {
        matches!(
            model.reference(reference).resolution,
            Resolution::BuiltinOrStar | Resolution::StarImport | Resolution::Unresolved
        )
    });
    let written = tree.identifier(*id);
    unbound
        && paths
            .iter()
            .any(|path| path.rsplit('.').next() == Some(&*written))
}

pub(crate) fn named<'model>(
    model: &'model Semantic,
    ast: &'model Ast,
    place: Place,
) -> Named<'model> {
    add_all(model, ast, place, Named::default())
}

pub(crate) fn names_within(model: &Semantic, ast: &Ast, place: Place, most: usize) -> NamesWithin {
    let named = add_all(model, ast, place, starting(None, Some(most)));
    NamesWithin {
        scanned: named.scanned,
        names: (!named.is_cut).then(|| named.every()),
    }
}

fn starting<'model>(enough: Option<usize>, most: Option<usize>) -> Named<'model> {
    Named {
        enough,
        most,
        ..Named::default()
    }
}

pub(crate) fn only(model: &Semantic, ast: &Ast, place: Place) -> Option<QualifiedName> {
    let is_mixed = is_bound_often(model, ast, place)
        && add_all(model, ast, place, starting(Some(ENOUGH), None)).is_mixed();
    if is_mixed {
        return None;
    }
    named(model, ast, place).only()
}

fn is_bound_often(model: &Semantic, ast: &Ast, place: Place) -> bool {
    let node = head(model.tree(ast, place), place.node);
    let reference = model.reference_at(Place { node, ..place });
    reference.is_some_and(|id| {
        let resolution = model.reference(id).resolution;
        matches!(resolution, Resolution::Symbol(symbol)
            if model.symbol(symbol).bindings.len() > ENOUGH)
    })
}

fn head(tree: &Ast, node: NodeId) -> NodeId {
    let mut node = node;
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = tree.kind(node) {
        node = *value;
    }
    node
}

fn add_all<'model>(
    model: &'model Semantic,
    ast: &'model Ast,
    place: Place,
    mut found: Named<'model>,
) -> Named<'model> {
    let tree = model.tree(ast, place);
    let node = head(tree, place.node);
    let Some(reference) = model.reference_at(Place { node, ..place }) else {
        return found;
    };
    add_names(model, ast, model.reference(reference), &mut found);
    if found.is_empty() {
        return found;
    }
    found.attributes = attributes(tree, place.node);
    found
}

fn add_names<'model>(
    model: &'model Semantic,
    ast: &Ast,
    reference: &Reference,
    found: &mut Named<'model>,
) {
    match reference.resolution {
        Resolution::Symbol(symbol) => add_symbol(model, ast, (symbol, reference), found),
        Resolution::Builtin | Resolution::BuiltinOrStar => {
            found.add_builtin(model.name(reference.name));
        }
        Resolution::ClassCell(scope) => {
            let path = definition_path(model, ast, scope);
            found.add(path.map(|path| Cow::Owned(QualifiedName::local(path))));
        }
        Resolution::ClassAttribute
        | Resolution::ModuleAttribute
        | Resolution::StarImport
        | Resolution::Unresolved => {}
    }
}

fn add_symbol<'model>(
    model: &'model Semantic,
    ast: &Ast,
    (id, reference): (SymbolId, &Reference),
    found: &mut Named<'model>,
) {
    if !add_reached(model, ast, (id, reference), found) {
        return;
    }
    let symbol = model.symbol(id);
    let name = model.name(symbol.name);
    if model.scope(symbol.scope).kind == ScopeKind::Module {
        found.add_builtin(name);
        return;
    }
    match of_module(model, symbol.name) {
        Resolution::Symbol(outside) => {
            add_symbol(model, ast, (outside, reference), found);
        }
        Resolution::Builtin | Resolution::BuiltinOrStar => found.add_builtin(name),
        Resolution::ClassCell(_)
        | Resolution::ClassAttribute
        | Resolution::ModuleAttribute
        | Resolution::StarImport
        | Resolution::Unresolved => {}
    }
}

pub(crate) fn of_binding(model: &Semantic, ast: &Ast, binding: &Binding) -> Option<QualifiedName> {
    match binding.kind {
        BindingKind::Import(id) => Some(of_import(model, id)),
        BindingKind::Function | BindingKind::Class | BindingKind::TypeAlias => {
            local(model, ast, binding)
        }
        BindingKind::Assignment
        | BindingKind::AugmentedAssignment
        | BindingKind::AnnotatedAssignment
        | BindingKind::NamedExpression
        | BindingKind::For
        | BindingKind::With
        | BindingKind::MatchCapture
        | BindingKind::ExceptHandler => {
            if is_in_function(model, binding.scope) {
                return None;
            }
            local(model, ast, binding)
        }
        BindingKind::Parameter
        | BindingKind::TypeParameter
        | BindingKind::Comprehension
        | BindingKind::Declaration
        | BindingKind::HandlerEnd
        | BindingKind::Deletion => None,
    }
}

pub(crate) fn of_import(model: &Semantic, id: ImportId) -> QualifiedName {
    match model.import(id) {
        Import::Module {
            path,
            renamed: true,
        } => QualifiedName::absolute(path.clone()),
        Import::Module {
            path,
            renamed: false,
        } => {
            let first = path.split('.').next().unwrap_or_default();
            QualifiedName::absolute(first.to_owned())
        }
        Import::Member {
            level,
            module,
            name,
        } => QualifiedName {
            root: if *level == 0 {
                Root::Absolute
            } else {
                Root::Relative(*level)
            },
            path: match module {
                Some(module) => format!("{module}.{name}"),
                None => name.clone(),
            },
        },
    }
}

fn is_in_function(model: &Semantic, scope: ScopeId) -> bool {
    ancestors(&model.scopes, scope)
        .any(|(_, scope)| matches!(scope.kind, ScopeKind::Function | ScopeKind::Lambda))
}

fn local(model: &Semantic, ast: &Ast, binding: &Binding) -> Option<QualifiedName> {
    let mut path = container(model, ast, binding.scope)?;
    path.push_str(&ast.identifier(binding.range));
    Some(QualifiedName::local(path))
}

fn definition_path(model: &Semantic, ast: &Ast, scope: ScopeId) -> Option<String> {
    let mut path = container(model, ast, scope)?;
    path.pop();
    Some(path)
}

fn container(model: &Semantic, ast: &Ast, scope: ScopeId) -> Option<String> {
    let mut parts = Vec::new();
    for (_, scope) in ancestors(&model.scopes, scope) {
        match scope.kind {
            ScopeKind::Class | ScopeKind::Function => {
                let NodeKind::Stmt(statement) = ast.kind(scope.place.node) else {
                    return None;
                };
                parts.push(definition_name(ast, statement)?);
            }
            ScopeKind::Lambda => parts.push("<lambda>.<locals>.".to_owned()),
            ScopeKind::Module
            | ScopeKind::Comprehension
            | ScopeKind::Generator
            | ScopeKind::TypeParameters
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias
            | ScopeKind::Annotation => {}
        }
    }
    parts.reverse();
    Some(parts.concat())
}

fn definition_name(ast: &Ast, statement: &Stmt) -> Option<String> {
    if let Stmt::ClassDef { name, .. } = statement {
        return Some(format!("{}.", ast.identifier(*name)));
    }
    if let Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. } = statement {
        return Some(format!("{}.<locals>.", ast.identifier(*name)));
    }
    None
}
