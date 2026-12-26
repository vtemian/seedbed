use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, ScopeKind};

use super::names_builtin;
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNEXPECTED_SPECIAL_METHOD_SIGNATURE: Rule = Rule {
    name: "unexpected-special-method-signature",
    summary: "a special method with the wrong number of parameters",
    advice: "give the method the parameters Python passes to it",
    origin: Origin::Ruff("PLE0302"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn expected(name: &str) -> Option<(usize, usize)> {
    match name {
        "__del__" | "__repr__" | "__str__" | "__bytes__" | "__hash__" | "__bool__" | "__dir__"
        | "__len__" | "__length_hint__" | "__iter__" | "__reversed__" | "__neg__" | "__pos__"
        | "__abs__" | "__invert__" | "__complex__" | "__int__" | "__float__" | "__index__"
        | "__trunc__" | "__floor__" | "__ceil__" | "__enter__" | "__aenter__"
        | "__getnewargs_ex__" | "__getnewargs__" | "__getstate__" | "__reduce__" | "__copy__"
        | "__await__" | "__aiter__" | "__anext__" | "__fspath__" | "__subclasses__"
        | "__next__" => Some((0, 0)),
        "__format__" | "__lt__" | "__le__" | "__eq__" | "__ne__" | "__gt__" | "__ge__"
        | "__getattr__" | "__getattribute__" | "__delattr__" | "__delete__"
        | "__instancecheck__" | "__subclasscheck__" | "__getitem__" | "__missing__"
        | "__delitem__" | "__contains__" | "__add__" | "__sub__" | "__mul__" | "__truediv__"
        | "__floordiv__" | "__rfloordiv__" | "__mod__" | "__divmod__" | "__lshift__"
        | "__rshift__" | "__and__" | "__xor__" | "__or__" | "__radd__" | "__rsub__"
        | "__rmul__" | "__rtruediv__" | "__rmod__" | "__rdivmod__" | "__rpow__" | "__rlshift__"
        | "__rrshift__" | "__rand__" | "__rxor__" | "__ror__" | "__iadd__" | "__isub__"
        | "__imul__" | "__itruediv__" | "__ifloordiv__" | "__imod__" | "__ilshift__"
        | "__irshift__" | "__iand__" | "__ixor__" | "__ior__" | "__ipow__" | "__setstate__"
        | "__reduce_ex__" | "__deepcopy__" | "__matmul__" | "__rmatmul__" | "__imatmul__"
        | "__buffer__" | "__class_getitem__" | "__mro_entries__" | "__release_buffer__"
        | "__subclasshook__" => Some((1, 1)),
        "__setattr__" | "__get__" | "__set__" | "__setitem__" | "__set_name__" => Some((2, 2)),
        "__exit__" | "__aexit__" => Some((3, 3)),
        "__round__" => Some((0, 1)),
        "__pow__" => Some((1, 2)),
        _ => None,
    }
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::FunctionDef, NodeType::AsyncFunctionDef];
    for function in file.ast.of_kinds(&kinds) {
        let Some(name) = file.ast.function_name(function) else {
            continue;
        };
        if let Some(parameters) = expected(&name) {
            check_method(file, (function, &name), parameters, found);
        }
    }
}

fn check_method(
    file: &FileContext<'_>,
    (function, name): (NodeId, &str),
    (lowest, highest): (usize, usize),
    found: &mut Diagnostics,
) {
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            name: written,
            args,
            decorator_list,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name: written,
            args,
            decorator_list,
            ..
        },
    ) = file.ast.kind(function)
    else {
        return;
    };
    let NodeKind::Arguments(arguments) = file.ast.kind(*args) else {
        return;
    };
    let scope = file.semantic.scope_of(Place::file(function));
    if !scope.is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Class)
        || arguments.kwonlyargs.len != 0
        || arguments.kwarg.is_some()
        || (arguments.args.len == 0 && arguments.vararg.is_none())
    {
        return;
    }
    let actual = file.ast.list(arguments.posonlyargs).len() + file.ast.list(arguments.args).len();
    let mandatory = actual.saturating_sub(file.ast.list(arguments.defaults).len());
    let is_static = file
        .ast
        .list(*decorator_list)
        .iter()
        .any(|decorator| names_builtin(file, *decorator, "staticmethod"));
    let receiver = usize::from(!is_static);
    let (lowest, highest) = (lowest + receiver, highest + receiver);
    let takes_more = arguments.vararg.is_some();
    let is_valid = if lowest == highest {
        mandatory == lowest || (mandatory < lowest && (takes_more || actual >= lowest))
    } else if mandatory >= lowest {
        mandatory <= highest
    } else {
        takes_more || actual <= highest
    };
    if !is_valid {
        let message = message(name, (lowest, highest), actual);
        found.push_range(&file.place, *written, message);
    }
}

fn message(name: &str, (lowest, highest): (usize, usize), actual: usize) -> String {
    let wanted = match (lowest == highest, lowest) {
        (true, 1) => "1 parameter".to_owned(),
        (true, _) => format!("{lowest} parameters"),
        (false, _) => format!("between {lowest} and {highest} parameters"),
    };
    let verb = if actual > 1 { "were" } else { "was" };
    format!("the special method {name} expects {wanted}, {actual} {verb} given")
}
