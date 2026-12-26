use seedbed_python::{Expr, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, ScopeKind};

use super::function_exits::{self, Exits};
use crate::diagnostic::Diagnostics;
use crate::ruff::python_type::{self, PythonType};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

#[derive(Clone, Copy)]
struct Method {
    name: &'static str,
    returns: PythonType,
    message: &'static str,
}

pub(super) const INVALID_BOOL_RETURN_TYPE: Rule = Rule {
    name: "invalid-bool-return-type",
    summary: "a __bool__ that returns the wrong type",
    advice: "return the type Python expects from the method",
    origin: Origin::Ruff("PLE0304"),
    exempt_roles: &[],
    check: Check::File(check_bool),
};

pub(super) const INVALID_BYTES_RETURN_TYPE: Rule = Rule {
    name: "invalid-bytes-return-type",
    summary: "a __bytes__ that returns the wrong type",
    advice: "return the type Python expects from the method",
    origin: Origin::Ruff("PLE0308"),
    exempt_roles: &[],
    check: Check::File(check_bytes),
};

pub(super) const INVALID_HASH_RETURN_TYPE: Rule = Rule {
    name: "invalid-hash-return-type",
    summary: "a __hash__ that returns the wrong type",
    advice: "return the type Python expects from the method",
    origin: Origin::Ruff("PLE0309"),
    exempt_roles: &[],
    check: Check::File(check_hash),
};

pub(super) const INVALID_INDEX_RETURN_TYPE: Rule = Rule {
    name: "invalid-index-return-type",
    summary: "an __index__ that returns the wrong type",
    advice: "return the type Python expects from the method",
    origin: Origin::Ruff("PLE0305"),
    exempt_roles: &[],
    check: Check::File(check_index),
};

pub(super) const INVALID_LENGTH_RETURN_TYPE: Rule = Rule {
    name: "invalid-length-return-type",
    summary: "a __len__ that returns the wrong type",
    advice: "return the type Python expects from the method",
    origin: Origin::Ruff("PLE0303"),
    exempt_roles: &[],
    check: Check::File(check_length),
};

pub(super) const INVALID_STR_RETURN_TYPE: Rule = Rule {
    name: "invalid-str-return-type",
    summary: "a __str__ that returns the wrong type",
    advice: "return the type Python expects from the method",
    origin: Origin::Ruff("PLE0307"),
    exempt_roles: &[],
    check: Check::File(check_str),
};

fn check_bool(file: &FileContext<'_>, found: &mut Diagnostics) {
    let method = Method {
        name: "__bool__",
        returns: PythonType::Bool,
        message: "__bool__ should return bool",
    };
    check_methods(file, method, found);
}

fn check_bytes(file: &FileContext<'_>, found: &mut Diagnostics) {
    let method = Method {
        name: "__bytes__",
        returns: PythonType::Bytes,
        message: "__bytes__ should return bytes",
    };
    check_methods(file, method, found);
}

fn check_hash(file: &FileContext<'_>, found: &mut Diagnostics) {
    let method = Method {
        name: "__hash__",
        returns: PythonType::Integer,
        message: "__hash__ should return int",
    };
    check_methods(file, method, found);
}

fn check_index(file: &FileContext<'_>, found: &mut Diagnostics) {
    let method = Method {
        name: "__index__",
        returns: PythonType::Integer,
        message: "__index__ should return int",
    };
    check_methods(file, method, found);
}

fn check_length(file: &FileContext<'_>, found: &mut Diagnostics) {
    let method = Method {
        name: "__len__",
        returns: PythonType::Integer,
        message: "__len__ should return a non-negative integer",
    };
    check_methods(file, method, found);
}

fn check_str(file: &FileContext<'_>, found: &mut Diagnostics) {
    let method = Method {
        name: "__str__",
        returns: PythonType::String,
        message: "__str__ should return str",
    };
    check_methods(file, method, found);
}

fn check_methods(file: &FileContext<'_>, method: Method, found: &mut Diagnostics) {
    let kinds = [NodeType::FunctionDef, NodeType::AsyncFunctionDef];
    for function in file.ast.of_kinds(&kinds) {
        if file.ast.function_name(function).as_deref() == Some(method.name) {
            check_method(file, function, method, found);
        }
    }
}

fn check_method(file: &FileContext<'_>, function: NodeId, method: Method, found: &mut Diagnostics) {
    let NodeKind::Stmt(
        Stmt::FunctionDef { name, body, .. } | Stmt::AsyncFunctionDef { name, body, .. },
    ) = file.ast.kind(function)
    else {
        return;
    };
    let scope = file.semantic.scope_of(Place::file(function));
    if !scope.is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Class)
        || function_exits::is_stub(file, *body)
    {
        return;
    }
    let Exits { end, returns } = function_exits::of(file, *body);
    if end.always_raises() {
        return;
    }
    if end.is_implicit() {
        found.push_range(&file.place, *name, method.message.to_owned());
        return;
    }
    for statement in returns {
        let NodeKind::Stmt(Stmt::Return { value }) = file.ast.kind(statement) else {
            continue;
        };
        let Some(value) = *value else {
            found.push(file, statement, method.message.to_owned());
            continue;
        };
        let is_negative = method.name == "__len__" && is_negation(file, value);
        if is_negative || !python_type::may_be(file.ast, value, &[method.returns]) {
            found.push(file, value, method.message.to_owned());
        }
    }
}

fn is_negation(file: &FileContext<'_>, value: NodeId) -> bool {
    matches!(
        file.ast.kind(value),
        NodeKind::Expr(Expr::UnaryOp {
            op: UnaryOperator::USub,
            ..
        })
    )
}
