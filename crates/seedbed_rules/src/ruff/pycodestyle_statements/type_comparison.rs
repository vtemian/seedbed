use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, QuotedId, Resolution};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TYPE_COMPARISON: Rule = Rule {
    name: "type-comparison",
    summary: "types compared by == or !=",
    advice: "use isinstance, or is",
    origin: Origin::Ruff("E721"),
    exempt_roles: &[],
    check: Check::File(check),
};

const TYPES: [&str; 92] = [
    "bool",
    "bytearray",
    "bytes",
    "classmethod",
    "complex",
    "dict",
    "enumerate",
    "filter",
    "float",
    "frozenset",
    "int",
    "list",
    "map",
    "memoryview",
    "object",
    "property",
    "range",
    "reversed",
    "set",
    "slice",
    "staticmethod",
    "str",
    "super",
    "tuple",
    "type",
    "zip",
    "ArithmeticError",
    "AssertionError",
    "AttributeError",
    "BaseException",
    "BlockingIOError",
    "BrokenPipeError",
    "BufferError",
    "BytesWarning",
    "ChildProcessError",
    "ConnectionAbortedError",
    "ConnectionError",
    "ConnectionRefusedError",
    "ConnectionResetError",
    "DeprecationWarning",
    "EnvironmentError",
    "EOFError",
    "Exception",
    "FileExistsError",
    "FileNotFoundError",
    "FloatingPointError",
    "FutureWarning",
    "GeneratorExit",
    "ImportError",
    "ImportWarning",
    "IndentationError",
    "IndexError",
    "InterruptedError",
    "IOError",
    "IsADirectoryError",
    "KeyboardInterrupt",
    "KeyError",
    "LookupError",
    "MemoryError",
    "ModuleNotFoundError",
    "NameError",
    "NotADirectoryError",
    "NotImplementedError",
    "OSError",
    "OverflowError",
    "PendingDeprecationWarning",
    "PermissionError",
    "ProcessLookupError",
    "RecursionError",
    "ReferenceError",
    "ResourceWarning",
    "RuntimeError",
    "RuntimeWarning",
    "StopAsyncIteration",
    "StopIteration",
    "SyntaxError",
    "SyntaxWarning",
    "SystemError",
    "SystemExit",
    "TabError",
    "TimeoutError",
    "TypeError",
    "UnboundLocalError",
    "UnicodeDecodeError",
    "UnicodeEncodeError",
    "UnicodeError",
    "UnicodeTranslateError",
    "UnicodeWarning",
    "UserWarning",
    "ValueError",
    "Warning",
    "ZeroDivisionError",
];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let quoted = file.semantic.quoted().map(|(id, _)| Some(id));
    for tree in std::iter::once(None).chain(quoted) {
        let ast = file.semantic.tree(file.ast, place(tree, file.ast.root()));
        for node in ast.of_kind(NodeType::Compare) {
            check_comparison(file, place(tree, node), found);
        }
    }
}

fn place(quoted: Option<QuotedId>, node: NodeId) -> Place {
    Place { quoted, node }
}

fn check_comparison(file: &FileContext<'_>, compare: Place, found: &mut Diagnostics) {
    let ast = file.semantic.tree(file.ast, compare);
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(compare.node)
    else {
        return;
    };
    let mut before = *left;
    for (op, after) in ast.operators(*ops).iter().zip(ast.list(*comparators)) {
        let sides = [place(compare.quoted, before), place(compare.quoted, *after)];
        before = *after;
        if matches!(op, CmpOperator::Eq | CmpOperator::NotEq)
            && sides.iter().any(|side| is_type(file, *side))
            && !sides.iter().any(|side| is_dtype(file, *side))
        {
            let message = "use `is` and `is not` for type comparisons, or `isinstance()`";
            let range = file.semantic.range(file.ast, compare);
            found.push_range(&file.place, range, message.to_owned());
        }
    }
}

fn is_type(file: &FileContext<'_>, side: Place) -> bool {
    let ast = file.semantic.tree(file.ast, side);
    match ast.kind(side.node) {
        NodeKind::Expr(Expr::Call { func, .. }) => {
            is_named(file, place(side.quoted, *func), "builtins.type")
        }
        NodeKind::Expr(Expr::Name { id, .. }) => {
            let written = &*ast.identifier(*id);
            TYPES.contains(&written) && is_named(file, side, &format!("builtins.{written}"))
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
        | NodeKind::TypeParam(_) => false,
    }
}

fn is_dtype(file: &FileContext<'_>, side: Place) -> bool {
    let ast = file.semantic.tree(file.ast, side);
    match ast.kind(side.node) {
        NodeKind::Expr(Expr::Call { func, .. }) => {
            is_named(file, place(side.quoted, *func), "numpy.dtype")
        }
        NodeKind::Expr(Expr::Attribute { attr, .. }) => ast.identifier(*attr) == "dtype",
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
        | NodeKind::TypeParam(_) => false,
    }
}

fn is_named(file: &FileContext<'_>, expression: Place, path: &str) -> bool {
    let named = file.semantic.qualified_name(file.ast, expression);
    named.is_some_and(|name| name.is(path)) || is_hidden_by_star(file, expression, path)
}

fn is_hidden_by_star(file: &FileContext<'_>, expression: Place, path: &str) -> bool {
    let ast = file.semantic.tree(file.ast, expression);
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(expression.node) else {
        return false;
    };
    let through_star = file
        .semantic
        .reference_at(expression)
        .is_some_and(|reference| {
            matches!(
                file.semantic.reference(reference).resolution,
                Resolution::BuiltinOrStar
            )
        });
    through_star && path.strip_prefix("builtins.") == Some(&*ast.identifier(*id))
}
