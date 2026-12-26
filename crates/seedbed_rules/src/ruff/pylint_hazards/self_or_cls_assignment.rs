use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::method_kind::{MethodKind, method_kind};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const SELF_OR_CLS_ASSIGNMENT: Rule = Rule {
    name: "self-or-cls-assignment",
    summary: "an assignment to self or cls in a method",
    advice: "use a different variable name",
    origin: Origin::Ruff("PLW0642"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
enum Method {
    Instance,
    Class,
    New,
}

impl Method {
    fn argument(self) -> &'static str {
        match self {
            Method::Instance => "self",
            Method::Class | Method::New => "cls",
        }
    }

    fn word(self) -> &'static str {
        match self {
            Method::Instance => "instance",
            Method::Class => "class",
            Method::New => "`__new__`",
        }
    }
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::Assign, NodeType::AnnAssign];
    for statement in file.ast.of_kinds(&kinds) {
        let Some(targets) = targets_of(file.ast, statement) else {
            continue;
        };
        check_targets(file, (statement, targets), found);
    }
}

fn targets_of(ast: &Ast, statement: NodeId) -> Option<&[NodeId]> {
    let NodeKind::Stmt(written) = ast.kind(statement) else {
        return None;
    };
    if let Stmt::Assign { targets, .. } = written {
        return Some(ast.list(*targets));
    }
    let Stmt::AnnAssign { target, .. } = written else {
        return None;
    };
    Some(std::slice::from_ref(target))
}

fn check_targets(
    file: &FileContext<'_>,
    (statement, targets): (NodeId, &[NodeId]),
    found: &mut Diagnostics,
) {
    let mut waiting = targets.to_vec();
    let mut named = Vec::new();
    while let Some(target) = waiting.pop() {
        let NodeKind::Expr(expression) = file.ast.kind(target) else {
            continue;
        };
        if let Expr::Name { id, .. } = expression {
            let name = file.ast.identifier(*id);
            if name == "self" || name == "cls" {
                named.push((target, name));
            }
        } else if let Expr::Tuple { elts, .. } | Expr::List { elts, .. } = expression {
            waiting.extend_from_slice(file.ast.list(*elts));
        } else if let Expr::Starred { value, .. } = expression {
            waiting.push(*value);
        }
    }
    if named.is_empty() {
        return;
    }
    let Some(method) = enclosing_method(file, statement) else {
        return;
    };
    for (target, name) in named {
        if name == method.argument() {
            let message = format!("reassigned `{name}` variable in {} method", method.word());
            found.push(file, target, message);
        }
    }
}

fn enclosing_method(file: &FileContext<'_>, statement: NodeId) -> Option<Method> {
    let function = scope_around(file.ast, statement)?;
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        file.ast.kind(function)
    else {
        return None;
    };
    let method = match method_kind(file, function)? {
        MethodKind::Static => return None,
        MethodKind::Class => Method::Class,
        MethodKind::New => Method::New,
        MethodKind::Instance => Method::Instance,
    };
    let first = first_parameter(file.ast, *args)?;
    (first == method.argument()).then_some(method)
}

fn scope_around(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let mut parent = ast.parent(node);
    while let Some(node) = parent {
        if ast.opens_scope(node) {
            return Some(node);
        }
        parent = ast.parent(node);
    }
    None
}

fn first_parameter(ast: &Ast, arguments: NodeId) -> Option<std::borrow::Cow<'_, str>> {
    let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
        return None;
    };
    let posonly = ast.list(arguments.posonlyargs).first();
    let first = posonly.or_else(|| ast.list(arguments.args).first())?;
    let NodeKind::Arg(argument) = ast.kind(*first) else {
        return None;
    };
    Some(ast.identifier(argument.arg))
}
