use std::collections::HashSet;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Constant;
use seedbed_python_semantic::{BindingKind, Place, Target};

use crate::ruff::seen_name::{self, When};
use crate::ruff::typing_places;
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Variable,
    Tuple,
    Specification,
}

#[derive(Clone, Copy)]
pub(super) struct TypeVar<'file> {
    pub(super) name: &'file str,
    pub(super) kind: Kind,
    pub(super) restricted: bool,
    pub(super) defaulted: bool,
}

pub(super) struct Referenced<'file> {
    pub(super) variables: Vec<TypeVar<'file>>,
    pub(super) skipped: bool,
}

impl<'file> Referenced<'file> {
    pub(super) fn new() -> Self {
        Self {
            variables: Vec::new(),
            skipped: false,
        }
    }

    pub(super) fn read(&mut self, file: &FileContext<'file>, (root, statement): (NodeId, NodeId)) {
        let ast: &'file seedbed_python_ast::Ast = file.ast;
        let mut waiting = vec![root];
        while let Some(node) = waiting.pop() {
            if is_any_string(file, node, statement) {
                self.variables.push(TypeVar {
                    name: "AnyStr",
                    kind: Kind::Variable,
                    restricted: true,
                    defaulted: false,
                });
                continue;
            }
            if let NodeKind::Expr(Expr::Name {
                ctx: ExprContext::Load,
                ..
            }) = ast.kind(node)
            {
                self.name(file, node, statement);
                continue;
            }
            let from = waiting.len();
            waiting.extend(ast.children(node));
            waiting[from..].reverse();
        }
    }

    fn name(&mut self, file: &FileContext<'file>, node: NodeId, statement: NodeId) {
        match type_var(file, node, statement) {
            Some(variable) => self.variables.push(variable),
            None => self.skipped = true,
        }
    }

    pub(super) fn keep_first_of_each_name(&mut self) {
        let mut seen = HashSet::new();
        self.variables.retain(|variable| seen.insert(variable.name));
    }
}

pub(super) fn is_supported(variables: &[TypeVar<'_>]) -> bool {
    variables.iter().all(|variable| {
        !variable.defaulted && (variable.kind == Kind::Variable || !variable.restricted)
    })
}

pub(super) fn are_distinct(variables: &[TypeVar<'_>]) -> bool {
    let mut seen = HashSet::new();
    variables.iter().all(|variable| seen.insert(variable.name))
}

pub(super) fn is_nested(file: &FileContext<'_>, statement: NodeId) -> bool {
    file.ast.enclosing_function(statement).is_some()
        || file.ast.enclosing_class(statement).is_some()
}

fn is_any_string(file: &FileContext<'_>, node: NodeId, statement: NodeId) -> bool {
    typing_places::annotates(file, (statement, node), "AnyStr")
        && ["bytes", "str"].iter().all(|builtin| {
            let read = (Place::file(node), When::After(statement));
            seen_name::target_when(file, read, builtin) == Target::Builtin
        })
}

pub(super) fn type_var<'file>(
    file: &FileContext<'file>,
    name: NodeId,
    statement: NodeId,
) -> Option<TypeVar<'file>> {
    let ast: &'file seedbed_python_ast::Ast = file.ast;
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(name) else {
        return None;
    };
    let assignment = assigned_by(file, (name, &ast.identifier(*id)), statement)?;
    let NodeKind::Stmt(Stmt::Assign { value, .. }) = ast.kind(assignment) else {
        return None;
    };
    let plain = TypeVar {
        name: ast.text(*id),
        kind: Kind::Variable,
        restricted: false,
        defaulted: false,
    };
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(*value) {
        return typing_places::is_typing(file, Place::file(*value), "TypeVar").then_some(plain);
    }
    called(file, *value, plain)
}

fn called<'file>(
    file: &FileContext<'file>,
    value: NodeId,
    plain: TypeVar<'file>,
) -> Option<TypeVar<'file>> {
    let ast: &'file seedbed_python_ast::Ast = file.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(value)
    else {
        return None;
    };
    let kind = [
        ("TypeVar", Kind::Variable),
        ("TypeVarTuple", Kind::Tuple),
        ("ParamSpec", Kind::Specification),
    ]
    .into_iter()
    .find(|(member, _)| typing_places::is_typing(file, Place::file(*func), member))?
    .1;
    let arguments = ast.list(*args);
    let named = arguments
        .first()
        .is_some_and(|first| matches!(ast.constant(*first), Some(Constant::Text(_))));
    let keywords: Vec<&str> = ast
        .list(*keywords)
        .iter()
        .filter_map(|keyword| keyword_name(ast, *keyword))
        .collect();
    named.then_some(TypeVar {
        kind,
        restricted: keywords.contains(&"bound") || arguments.len() > 1,
        defaulted: keywords.contains(&"default"),
        ..plain
    })
}

fn keyword_name(ast: &seedbed_python_ast::Ast, keyword: NodeId) -> Option<&str> {
    let NodeKind::Keyword(keyword) = ast.kind(keyword) else {
        return None;
    };
    Some(ast.text(keyword.arg?))
}

fn assigned_by(
    file: &FileContext<'_>,
    (name, written): (NodeId, &str),
    statement: NodeId,
) -> Option<NodeId> {
    let read = (Place::file(name), When::After(statement));
    let Target::Binding(id) = seen_name::target_when(file, read, written) else {
        return None;
    };
    let binding = file.semantic.binding(id);
    (binding.kind == BindingKind::Assignment)
        .then(|| file.ast.enclosing_statement(binding.place.node))?
}
