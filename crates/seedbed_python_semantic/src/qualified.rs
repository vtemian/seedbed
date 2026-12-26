use seedbed_python::{Expr, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::builtins::is_builtin;
use crate::id::{ImportId, ScopeId, SymbolId};
use crate::import::Import;
use crate::reaching::reaching;
use crate::reference::{Reference, Resolution};
use crate::resolve::of_module;
use crate::scope::{Place, ScopeKind, ancestors};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root {
    Absolute,
    Relative(u32),
    Local,
}

#[derive(Clone, Debug, PartialEq, Eq)]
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

    fn builtin(name: &str) -> Self {
        Self::absolute(format!("builtins.{name}"))
    }
}

type Candidates = Vec<Option<QualifiedName>>;

pub(crate) fn only(candidates: Candidates) -> Option<QualifiedName> {
    let mut candidates = candidates.into_iter();
    let first = candidates.next()??;
    candidates
        .all(|name| name.as_ref() == Some(&first))
        .then_some(first)
}

pub(crate) fn distinct(candidates: Candidates) -> Vec<QualifiedName> {
    let mut found: Vec<QualifiedName> = Vec::new();
    for name in candidates.into_iter().flatten() {
        if !found.contains(&name) {
            found.push(name);
        }
    }
    found
}

pub(crate) fn may_name(model: &Semantic, ast: &Ast, place: Place, paths: &[&str]) -> bool {
    let found = candidates(model, ast, place);
    if found
        .iter()
        .flatten()
        .any(|name| paths.iter().any(|path| name.is(path)))
    {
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

pub(crate) fn candidates(model: &Semantic, ast: &Ast, place: Place) -> Candidates {
    let tree = model.tree(ast, place);
    let mut attributes = Vec::new();
    let mut node = place.node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = tree.kind(node) {
        attributes.push(tree.identifier(*attr));
        node = *value;
    }
    let Some(reference) = model.reference_at(Place { node, ..place }) else {
        return Vec::new();
    };
    let mut found = of_reference(model, ast, model.reference(reference));
    for name in found.iter_mut().flatten() {
        for attribute in attributes.iter().rev() {
            name.path.push('.');
            name.path.push_str(attribute);
        }
    }
    found
}

fn of_reference(model: &Semantic, ast: &Ast, reference: &Reference) -> Candidates {
    match reference.resolution {
        Resolution::Symbol(symbol) => of_symbol(model, ast, symbol, reference),
        Resolution::Builtin => vec![Some(QualifiedName::builtin(model.name(reference.name)))],
        Resolution::ClassCell(scope) => {
            vec![definition_path(model, ast, scope).map(QualifiedName::local)]
        }
        Resolution::ClassAttribute
        | Resolution::ModuleAttribute
        | Resolution::BuiltinOrStar
        | Resolution::StarImport
        | Resolution::Unresolved => Vec::new(),
    }
}

fn of_symbol(model: &Semantic, ast: &Ast, id: SymbolId, reference: &Reference) -> Candidates {
    let reached = reaching(model, id, reference);
    let mut found: Candidates = reached
        .bindings
        .iter()
        .map(|id| of_binding(model, ast, model.binding(*id)))
        .collect();
    if !reached.may_be_unbound {
        return found;
    }
    let symbol = model.symbol(id);
    let name = model.name(symbol.name);
    match model.scope(symbol.scope).kind {
        ScopeKind::Module if is_builtin(name) => {
            let certain = model.stars.is_empty();
            found.push(certain.then(|| QualifiedName::builtin(name)));
        }
        ScopeKind::Class => match of_module(model, symbol.name) {
            Resolution::Symbol(outside) => {
                found.extend(of_symbol(model, ast, outside, reference));
            }
            Resolution::Builtin => found.push(Some(QualifiedName::builtin(name))),
            Resolution::BuiltinOrStar => found.push(None),
            Resolution::ClassCell(_)
            | Resolution::ClassAttribute
            | Resolution::ModuleAttribute
            | Resolution::StarImport
            | Resolution::Unresolved => {}
        },
        ScopeKind::Module
        | ScopeKind::Function
        | ScopeKind::Lambda
        | ScopeKind::Comprehension
        | ScopeKind::Generator
        | ScopeKind::TypeParameters
        | ScopeKind::TypeVariable
        | ScopeKind::TypeAlias
        | ScopeKind::Annotation => {}
    }
    found
}

fn of_binding(model: &Semantic, ast: &Ast, binding: &Binding) -> Option<QualifiedName> {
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
