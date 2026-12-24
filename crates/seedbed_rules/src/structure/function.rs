use seedbed_project::{Definition, DefinitionKind};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};

use crate::run::{FileContext, ProjectContext};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Owner {
    Module,
    Class,
    Function,
}

pub(super) struct Function<'run> {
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
    project.index.definitions().filter_map(|(_, definition)| {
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
