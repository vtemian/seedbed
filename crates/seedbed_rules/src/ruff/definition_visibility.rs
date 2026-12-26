use std::borrow::Cow;

use std::collections::HashSet;
use std::path::Path;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::ruff::{exported_names, star_builtins, typing_places};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DefinitionKind {
    Class,
    NestedClass,
    Function,
    NestedFunction,
    Method,
}

impl DefinitionKind {
    fn is_function(self) -> bool {
        match self {
            Self::Function | Self::NestedFunction | Self::Method => true,
            Self::Class | Self::NestedClass => false,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Definition {
    pub(super) node: NodeId,
    pub(super) kind: DefinitionKind,
    parent: Option<usize>,
    depth: usize,
    position: usize,
}

pub(super) struct Definitions<'file, 'run> {
    file: &'file FileContext<'run>,
    found: Vec<Definition>,
    exports: Option<HashSet<String>>,
}

impl<'file, 'run> Definitions<'file, 'run> {
    pub(super) fn new(file: &'file FileContext<'run>) -> Self {
        let ast = file.ast;
        let mut found: Vec<Definition> = Vec::new();
        for node in ast.of_kinds(&[
            NodeType::FunctionDef,
            NodeType::AsyncFunctionDef,
            NodeType::ClassDef,
        ]) {
            let parent = enclosing(ast, node).and_then(|outer| {
                let position = ast.position(outer)?;
                found
                    .binary_search_by_key(&position, |one| one.position)
                    .ok()
            });
            let definition = define(ast, node, parent, parent.map(|at| found[at]));
            found.push(definition);
        }
        Self {
            file,
            found,
            exports: exported_names::of_assignments(file),
        }
    }

    pub(super) fn in_ruff_order(&self) -> Vec<Definition> {
        let mut ordered = self.found.clone();
        ordered.sort_by_key(|definition| definition.depth);
        ordered
    }

    pub(super) fn is_public(&self, definition: Definition) -> bool {
        let mut current = Some(definition);
        while let Some(one) = current {
            if !self.is_public_below_its_parent(one) {
                return false;
            }
            current = one.parent.map(|at| self.found[at]);
        }
        !is_private_module(self.file)
    }

    fn is_public_below_its_parent(&self, definition: Definition) -> bool {
        let ast = self.file.ast;
        let Some(name) = name_of(ast, definition.node) else {
            return false;
        };
        let is_named_public = !name.starts_with('_');
        match definition.kind {
            DefinitionKind::Class | DefinitionKind::Function => {
                is_named_public && self.is_exported(&name)
            }
            DefinitionKind::NestedClass => {
                let parent = definition.parent.map(|at| self.found[at].kind);
                is_named_public && !parent.is_some_and(DefinitionKind::is_function)
            }
            DefinitionKind::NestedFunction => false,
            DefinitionKind::Method => {
                !is_setter_or_deleter(ast, definition.node, &name)
                    && (is_named_public || is_magic(&name))
            }
        }
    }

    fn is_exported(&self, name: &str) -> bool {
        let exports = self.exports.as_ref();
        exports.is_none_or(|names| names.contains(name))
    }
}

fn define(ast: &Ast, node: NodeId, parent: Option<usize>, outer: Option<Definition>) -> Definition {
    let is_class = matches!(ast.kind(node), NodeKind::Stmt(Stmt::ClassDef { .. }));
    let kind = match (outer.map(|outer| outer.kind), is_class) {
        (None, true) => DefinitionKind::Class,
        (None, false) => DefinitionKind::Function,
        (Some(_), true) => DefinitionKind::NestedClass,
        (Some(DefinitionKind::Class | DefinitionKind::NestedClass), false) => {
            DefinitionKind::Method
        }
        (Some(_), false) => DefinitionKind::NestedFunction,
    };
    let depth = outer.map_or(0, |outer| {
        outer.depth + usize::from(outer.kind.is_function())
    });
    Definition {
        node,
        kind,
        parent,
        depth,
        position: ast.position(node).unwrap_or_default(),
    }
}

fn enclosing(ast: &Ast, node: NodeId) -> Option<NodeId> {
    [ast.enclosing_function(node), ast.enclosing_class(node)]
        .into_iter()
        .flatten()
        .max_by_key(|outer| ast.position(*outer))
}

pub(super) fn name_of(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    if let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = ast.kind(node) {
        return Some(ast.identifier(*name));
    }
    ast.function_name(node)
}

pub(super) fn is_magic(name: &str) -> bool {
    name.starts_with("__") && name.ends_with("__")
}

fn is_private_module(file: &FileContext<'_>) -> bool {
    match file.module {
        Some(module) => module.is_private,
        None => Path::new(file.place.path)
            .file_stem()
            .and_then(|stem| stem.to_str())
            .is_some_and(|stem| stem.starts_with('_') && !is_magic(stem)),
    }
}

pub(super) fn decorators(ast: &Ast, node: NodeId) -> &[NodeId] {
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. }
        | Stmt::AsyncFunctionDef { decorator_list, .. }
        | Stmt::ClassDef { decorator_list, .. },
    ) = ast.kind(node)
    else {
        return &[];
    };
    ast.list(*decorator_list)
}

fn is_setter_or_deleter(ast: &Ast, node: NodeId, name: &str) -> bool {
    decorators(ast, node).iter().any(|decorator| {
        let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*decorator) else {
            return false;
        };
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
            return false;
        };
        ast.identifier(*id) == name && matches!(&*ast.identifier(*attr), "setter" | "deleter")
    })
}

pub(super) fn is_builtin_decorated(file: &FileContext<'_>, node: NodeId, builtin: &str) -> bool {
    decorators(file.ast, node).iter().any(|decorator| {
        star_builtins::qualified_name(file, *decorator).is_some_and(|name| {
            name.path
                .strip_prefix("builtins.")
                .is_some_and(|found| found == builtin && name.is(&name.path))
        })
    })
}

pub(super) fn is_typing_decorated(file: &FileContext<'_>, node: NodeId, member: &str) -> bool {
    decorators(file.ast, node)
        .iter()
        .any(|decorator| typing_places::is_typing(file, Place::file(*decorator), member))
}
