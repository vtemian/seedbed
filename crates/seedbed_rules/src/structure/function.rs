use std::collections::HashSet;

use seedbed_project::{CallSite, Definition, DefinitionId, DefinitionKind, ProjectIndex};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};
use seedbed_python_semantic::{Binding, BindingKind, Place, Symbol};

use crate::run::{FileContext, ProjectContext};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Owner {
    Module,
    Class,
    Function,
}

#[derive(Clone, Copy)]
pub(super) struct Function<'run> {
    pub(super) id: DefinitionId,
    pub(super) file: &'run FileContext<'run>,
    pub(super) definition: &'run Definition,
    pub(super) name: &'run str,
    pub(super) body: &'run [NodeId],
}

impl Function<'_> {
    pub(super) fn is_dunder(&self) -> bool {
        self.name.starts_with("__") && self.name.ends_with("__")
    }

    pub(super) fn owner(&self) -> Owner {
        let ast = self.file.ast;
        let place = |around: Option<NodeId>| around.and_then(|node| ast.position(node));
        let class = place(ast.enclosing_class(self.definition.node));
        let function = place(ast.enclosing_function(self.definition.node));
        if class > function {
            return Owner::Class;
        }
        if function.is_some() {
            return Owner::Function;
        }
        Owner::Module
    }

    pub(super) fn shares_its_name(&self, shared: &[HashSet<u32>]) -> bool {
        shared[self.definition.file.at()].contains(&self.definition.node.0)
    }

    pub(super) fn report_subject(&self) -> String {
        let name = self.file.ast.dotted_name(self.definition.node);
        name.unwrap_or_default()
    }
}

pub(super) fn functions<'run>(
    project: &'run ProjectContext<'run>,
) -> impl Iterator<Item = Function<'run>> {
    project.index.definitions().filter_map(|(id, definition)| {
        if definition.kind != DefinitionKind::Function {
            return None;
        }
        let file = &project.files[definition.file.at()];
        let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
            file.ast.kind(definition.node)
        else {
            return None;
        };
        Some(Function {
            id,
            file,
            definition,
            name: definition.name.rsplit('.').next()?,
            body: file.ast.list(*body),
        })
    })
}

pub(super) fn shared_definitions(project: &ProjectContext<'_>) -> Vec<HashSet<u32>> {
    project.files.iter().map(shared_in).collect()
}

fn shared_in(file: &FileContext<'_>) -> HashSet<u32> {
    let mut found = HashSet::new();
    for (_, symbol) in file.semantic.symbols() {
        found.extend(shared_by(file, symbol));
    }
    found
}

fn shared_by(file: &FileContext<'_>, symbol: &Symbol) -> Vec<u32> {
    let bindings = symbol.bindings.iter();
    let values: Vec<&Binding> = bindings
        .map(|id| file.semantic.binding(*id))
        .filter(|binding| binding.kind.holds_a_value())
        .collect();
    if values.len() < 2
        || !values
            .iter()
            .any(|binding| is_conditional(file.ast, binding))
    {
        return Vec::new();
    }
    let definitions = values
        .iter()
        .filter(|binding| binding.kind == BindingKind::Function && binding.place.quoted.is_none());
    definitions.map(|binding| binding.place.node.0).collect()
}

fn is_conditional(ast: &Ast, binding: &Binding) -> bool {
    if binding.scope != binding.written_in {
        return true;
    }
    let mut next = binding.place.quoted.is_none().then_some(binding.place.node);
    while let Some(node) = next {
        let kind = ast.kind(node);
        if opens_definition(kind) && node.0 != binding.place.node.0 {
            return false;
        }
        if is_compound(kind) && !opens_definition(kind) {
            return true;
        }
        next = ast.parent(node);
    }
    false
}

fn opens_definition(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(
            Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. }
        )
    )
}

pub(super) fn is_compound(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(
            Stmt::FunctionDef { .. }
                | Stmt::AsyncFunctionDef { .. }
                | Stmt::ClassDef { .. }
                | Stmt::If { .. }
                | Stmt::For { .. }
                | Stmt::AsyncFor { .. }
                | Stmt::While { .. }
                | Stmt::Try { .. }
                | Stmt::TryStar { .. }
                | Stmt::With { .. }
                | Stmt::AsyncWith { .. }
                | Stmt::Match { .. }
        )
    )
}

pub(super) fn constant_of(ast: &Ast, statement: NodeId) -> Option<Constant<'_>> {
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
        return None;
    };
    ast.constant(*value)
}

pub(super) fn is_placeholder(file: &FileContext<'_>, statement: NodeId) -> bool {
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = kind {
        return is_not_implemented(file, *exc);
    }
    matches!(kind, NodeKind::Stmt(Stmt::Pass))
}

fn is_not_implemented(file: &FileContext<'_>, raised: NodeId) -> bool {
    let class = if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(raised) {
        *func
    } else {
        raised
    };
    denotes(file, class, "builtins.NotImplementedError")
}

pub(super) fn denotes(file: &FileContext<'_>, node: NodeId, name: &str) -> bool {
    let names = file.semantic.qualified_names(file.ast, Place::file(node));
    names.iter().any(|one| one.is(name))
}

pub(super) fn is_stub(file: &FileContext<'_>, body: &[NodeId]) -> bool {
    let ast = file.ast;
    let is_docstring =
        |statement: &NodeId| matches!(constant_of(ast, *statement), Some(Constant::Text(_)));
    let mut actions = body.iter().filter(|statement| !is_docstring(statement));
    let Some(first) = actions.next() else {
        return true;
    };
    actions.next().is_none()
        && (is_placeholder(file, *first)
            || matches!(constant_of(ast, *first), Some(Constant::Ellipsis)))
}

pub(super) fn only_call<'run>(
    index: &'run ProjectIndex,
    function: &Function<'_>,
) -> Option<&'run CallSite> {
    let name = &function.definition.name;
    if index.is_half_read(name) {
        return None;
    }
    let [site] = index.calls(name) else {
        return None;
    };
    let home = function.definition.file;
    let ast = function.file.ast;
    let range = ast.range(function.definition.node);
    let is_own = site.file == home && {
        let called = ast.range(site.node).start;
        range.start <= called && called < range.end
    };
    if site.in_case || is_own || index.is_value(name) || index.is_ambiguous(name) {
        return None;
    }
    let is_imported = function.owner() == Owner::Module
        && (site.file != home || index.importers_of(name).iter().any(|file| *file != home));
    (!is_imported).then_some(site)
}
