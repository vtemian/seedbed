use std::borrow::Cow;

use seedbed_python::{Expr, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::id::{ImportId, ScopeId, SymbolId};
use crate::import::Import;
use crate::meaning::add_reached;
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

    fn absolute(path: String) -> Self {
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
        let mut rest = path;
        for attribute in &self.attributes {
            let before = rest.strip_suffix(attribute.as_ref());
            let Some(before) = before.and_then(|before| before.strip_suffix('.')) else {
                return false;
            };
            rest = before;
        }
        self.names.iter().any(|name| name.is(rest))
    }
}

pub(crate) fn may_name(model: &Semantic, ast: &Ast, place: Place, paths: &[&str]) -> bool {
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
    let tree = model.tree(ast, place);
    let mut found = Named::default();
    let mut node = place.node;
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = tree.kind(node) {
        node = *value;
    }
    let Some(reference) = model.reference_at(Place { node, ..place }) else {
        return found;
    };
    add_names(model, ast, model.reference(reference), &mut found);
    if found.is_empty() {
        return found;
    }
    let mut node = place.node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = tree.kind(node) {
        found.attributes.push(tree.identifier(*attr));
        node = *value;
    }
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
        Resolution::Builtin => found.add_builtin(model.name(reference.name)),
        Resolution::ClassCell(scope) => {
            let path = definition_path(model, ast, scope);
            found.add(path.map(|path| Cow::Owned(QualifiedName::local(path))));
        }
        Resolution::ClassAttribute
        | Resolution::ModuleAttribute
        | Resolution::BuiltinOrStar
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
        if model.stars.is_empty() {
            found.add_builtin(name);
        } else {
            found.add(None);
        }
        return;
    }
    match of_module(model, symbol.name) {
        Resolution::Symbol(outside) => {
            add_symbol(model, ast, (outside, reference), found);
        }
        Resolution::Builtin => found.add_builtin(name),
        Resolution::BuiltinOrStar => found.add(None),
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

fn of_import(model: &Semantic, id: ImportId) -> QualifiedName {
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
