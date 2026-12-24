use seedbed_project::{CallSite, Definition, DefinitionId, DefinitionKind, ProjectIndex};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};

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
            name: file.ast.function_name(definition.node)?,
            body: file.ast.list(*body),
        })
    })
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

pub(super) fn is_placeholder(ast: &Ast, statement: NodeId) -> bool {
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = kind {
        return is_not_implemented(ast, *exc);
    }
    matches!(kind, NodeKind::Stmt(Stmt::Pass))
}

fn is_not_implemented(ast: &Ast, raised: NodeId) -> bool {
    let class = if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(raised) {
        *func
    } else {
        raised
    };
    matches!(ast.kind(class), NodeKind::Expr(Expr::Name { id, .. })
        if ast.identifier(*id) == "NotImplementedError")
}

pub(super) fn is_stub(ast: &Ast, body: &[NodeId]) -> bool {
    let is_docstring =
        |statement: &NodeId| matches!(constant_of(ast, *statement), Some(Constant::Text(_)));
    let mut actions = body.iter().filter(|statement| !is_docstring(statement));
    let Some(first) = actions.next() else {
        return true;
    };
    actions.next().is_none()
        && (is_placeholder(ast, *first)
            || matches!(constant_of(ast, *first), Some(Constant::Ellipsis)))
}

pub(super) fn only_call<'run>(
    index: &'run ProjectIndex,
    function: &Function<'_>,
) -> Option<&'run CallSite> {
    let name = &function.definition.name;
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
