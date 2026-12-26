use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Binding, BindingKind, Import, Linear, Place};

use crate::ruff::type_checking;
use crate::run::FileContext;

const TRACEBACK_NAMES: &[&str] = &[
    "__tracebackhide__",
    "__traceback_info__",
    "__traceback_supplement__",
    "__debuggerskip__",
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Flavor {
    Class,
    Function,
    Import,
    Submodule,
    Member,
    Future,
    Assignment,
    Annotation,
    LoopVar,
    With,
    Unbinding,
    Export,
    Other,
}

impl Flavor {
    pub(super) fn is_import(self) -> bool {
        matches!(
            self,
            Self::Import | Self::Submodule | Self::Member | Self::Future
        )
    }
}

pub(super) fn linear<'file>(file: &FileContext<'file>) -> &'file Linear {
    file.semantic.linear(file.ast)
}

pub(super) fn flavor(file: &FileContext<'_>, binding: &Binding) -> Flavor {
    match binding.kind {
        BindingKind::Class => Flavor::Class,
        BindingKind::Function => Flavor::Function,
        BindingKind::Import(id) => match file.semantic.import(id) {
            Import::Module { path, renamed } if !renamed && path.contains('.') => Flavor::Submodule,
            Import::Module { .. } => Flavor::Import,
            Import::Member { level, module, .. }
                if *level == 0 && module.as_deref() == Some("__future__") =>
            {
                Flavor::Future
            }
            Import::Member { .. } => Flavor::Member,
        },
        BindingKind::Declaration => Flavor::Annotation,
        BindingKind::Deletion => Flavor::Unbinding,
        BindingKind::Parameter
        | BindingKind::TypeParameter
        | BindingKind::ExceptHandler
        | BindingKind::HandlerEnd => Flavor::Other,
        BindingKind::NamedExpression => Flavor::Assignment,
        BindingKind::TypeAlias
        | BindingKind::Assignment
        | BindingKind::AugmentedAssignment
        | BindingKind::AnnotatedAssignment
        | BindingKind::For
        | BindingKind::Comprehension
        | BindingKind::With
        | BindingKind::MatchCapture => {
            let is_module = binding.written_in == file.semantic.module_scope();
            stored(file.ast, binding.place.node, is_module)
        }
    }
}

fn stored(ast: &Ast, node: NodeId, is_module: bool) -> Flavor {
    let statement = statement_of(ast, node).map(|found| ast.kind(found));
    if is_module && statement.is_some_and(|found| assigns_exports(ast, found)) {
        return Flavor::Export;
    }
    if matches!(
        statement,
        Some(NodeKind::Stmt(Stmt::For { .. } | Stmt::AsyncFor { .. }))
    ) {
        return Flavor::LoopVar;
    }
    if matches!(
        statement,
        Some(NodeKind::Stmt(Stmt::With { .. } | Stmt::AsyncWith { .. }))
    ) {
        return Flavor::With;
    }
    Flavor::Assignment
}

fn assigns_exports(ast: &Ast, statement: &NodeKind) -> bool {
    let target = match statement {
        NodeKind::Stmt(Stmt::Assign { targets, .. }) => ast.list(*targets).first(),
        NodeKind::Stmt(Stmt::AugAssign { target, .. } | Stmt::AnnAssign { target, .. }) => {
            Some(target)
        }
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => None,
    };
    target.is_some_and(|target| {
        matches!(
            ast.kind(*target),
            NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "__all__"
        )
    })
}

pub(super) fn statement_of(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let mut next = Some(node);
    while let Some(found) = next {
        if matches!(ast.kind(found), NodeKind::Stmt(_)) {
            return Some(found);
        }
        next = ast.parent(found);
    }
    None
}

pub(super) fn imported_path(file: &FileContext<'_>, binding: &Binding) -> Option<String> {
    let BindingKind::Import(id) = binding.kind else {
        return None;
    };
    Some(match file.semantic.import(id) {
        Import::Module { path, .. } => path.clone(),
        Import::Member {
            level,
            module,
            name,
        } => {
            let mut path = module_text(*level, module.as_deref());
            if !path.is_empty() && !path.ends_with('.') {
                path.push('.');
            }
            path.push_str(name);
            path
        }
    })
}

pub(super) fn module_text(level: u32, module: Option<&str>) -> String {
    let dots = usize::try_from(level).unwrap_or_default();
    let mut text = ".".repeat(dots);
    text.push_str(module.unwrap_or_default());
    text
}

pub(super) fn is_dummy(name: &str) -> bool {
    name.strip_prefix('_')
        .is_some_and(|rest| rest.chars().all(|part| part == '_') || !rest.ends_with('_'))
}

pub(super) fn is_traceback_name(name: &str) -> bool {
    TRACEBACK_NAMES.contains(&name)
}

pub(super) fn is_typing(file: &FileContext<'_>, node: NodeId, name: &str) -> bool {
    file.semantic
        .qualified_name(file.ast, Place::file(node))
        .is_some_and(|found| {
            found.is(&format!("typing.{name}")) || found.is(&format!("typing_extensions.{name}"))
        })
}

pub(super) fn is_in_type_checking(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut next = Some(node);
    while let Some(found) = next {
        if let NodeKind::Stmt(Stmt::If { test, .. }) = file.ast.kind(found)
            && type_checking::is_test(file, *test)
        {
            return true;
        }
        next = file.ast.parent(found);
    }
    false
}
