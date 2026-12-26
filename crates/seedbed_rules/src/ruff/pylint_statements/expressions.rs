use seedbed_python::{Expr, NodeId, NodeKind, Pattern, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::constant_values;
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const EXCEPTIONS: [&str; 65] = [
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
    "EOFError",
    "EncodingWarning",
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
    "IsADirectoryError",
    "KeyError",
    "KeyboardInterrupt",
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

const ADDED_EXCEPTIONS: [(u32, &str); 4] = [
    (11, "BaseExceptionGroup"),
    (11, "ExceptionGroup"),
    (13, "PythonFinalizationError"),
    (15, "ImportCycleError"),
];

pub(super) const ASSERT_ON_STRING_LITERAL: Rule = Rule {
    name: "assert-on-string-literal",
    summary: "an assert that tests a string literal",
    advice: "assert a condition, and give the text as the message",
    origin: Origin::Ruff("PLW0129"),
    exempt_roles: &[],
    check: Check::File(asserted_text),
};

pub(super) const NAMED_EXPR_WITHOUT_CONTEXT: Rule = Rule {
    name: "named-expr-without-context",
    summary: "a named expression used as a statement",
    advice: "write a plain assignment",
    origin: Origin::Ruff("PLW0131"),
    exempt_roles: &[],
    check: Check::File(named_statements),
};

pub(super) const NAN_COMPARISON: Rule = Rule {
    name: "nan-comparison",
    summary: "a comparison with a NaN value",
    advice: "use math.isnan or np.isnan",
    origin: Origin::Ruff("PLW0177"),
    exempt_roles: &[],
    check: Check::File(nan_comparisons),
};

pub(super) const USELESS_EXCEPTION_STATEMENT: Rule = Rule {
    name: "useless-exception-statement",
    summary: "an exception that is built and not raised",
    advice: "add raise",
    origin: Origin::Ruff("PLW0133"),
    exempt_roles: &[],
    check: Check::File(unraised),
};

fn asserted_text(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kind(NodeType::Assert) {
        let NodeKind::Stmt(Stmt::Assert { test, .. }) = ast.kind(statement) else {
            continue;
        };
        if let Some(message) = assert_message(ast, *test) {
            found.push(file, *test, message.to_owned());
        }
    }
}

fn assert_message(ast: &Ast, test: NodeId) -> Option<&'static str> {
    const EMPTY: &str = "asserting on an empty string literal will never pass";
    const FILLED: &str = "asserting on a non-empty string literal will always pass";
    let is_empty = if let NodeKind::Expr(Expr::JoinedStr { values }) = ast.kind(test) {
        let values = ast.list(*values);
        let is_filled = values
            .iter()
            .any(|value| constant_values::is_filled_text(ast, *value));
        let is_written = values
            .iter()
            .all(|value| constant_values::text(ast, *value).is_some());
        if !is_filled && !is_written {
            return Some("asserting on a string literal may have unintended results");
        }
        !is_filled
    } else {
        match ast.constant(test) {
            Some(Constant::Text(written)) => written.is_empty(),
            Some(Constant::Bytes(bytes)) => bytes.is_empty(),
            Some(_) | None => return None,
        }
    };
    Some(if is_empty { EMPTY } else { FILLED })
}

fn named_statements(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kind(NodeType::Expr) {
        let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
            continue;
        };
        if matches!(ast.kind(*value), NodeKind::Expr(Expr::NamedExpr { .. })) {
            let message = "named expression used without context".to_owned();
            found.push(file, *value, message);
        }
    }
}

fn unraised(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kind(NodeType::Expr) {
        let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
            continue;
        };
        let Some(call) = call_arguments::call(ast, *value) else {
            continue;
        };
        if !matches!(
            ast.kind(call.func),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        ) {
            continue;
        }
        let name = file
            .semantic
            .callee(ast, *value)
            .cloned()
            .or_else(|| star_builtins::qualified_name(file, call.func));
        let is_builtin = name.is_some_and(|name| {
            name.path
                .strip_prefix("builtins.")
                .is_some_and(|name| is_exception(file, name))
        });
        if is_builtin {
            let message = "missing `raise` statement on exception".to_owned();
            found.push(file, statement, message);
        }
    }
}

fn is_exception(file: &FileContext<'_>, name: &str) -> bool {
    EXCEPTIONS.contains(&name)
        || ADDED_EXCEPTIONS
            .iter()
            .any(|(minor, added)| *added == name && target_version::targets(file, *minor))
}

fn nan_comparisons(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Compare) {
        let NodeKind::Expr(Expr::Compare {
            left, comparators, ..
        }) = site.ast.kind(site.node)
        else {
            continue;
        };
        for operand in std::iter::once(left).chain(site.ast.list(*comparators)) {
            check_operand(file, (site, *operand), found);
        }
    }
    for site in sites::of_kind(file, NodeType::MatchCase) {
        let NodeKind::MatchCase(case) = site.ast.kind(site.node) else {
            continue;
        };
        if let NodeKind::Pattern(Pattern::MatchValue { value }) = site.ast.kind(case.pattern) {
            check_operand(file, (site, *value), found);
        }
    }
}

fn check_operand<'file>(
    file: &FileContext<'file>,
    (site, operand): (Site<'file>, NodeId),
    found: &mut Diagnostics,
) {
    let is_path = matches!(
        site.ast.kind(operand),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    );
    let library = if is_path {
        nan_library(file, (site, operand))
    } else {
        is_nan_float(file, (site, operand)).then_some("math")
    };
    if let Some(library) = library {
        let message = format!("comparing against a NaN value; use `{library}.isnan` instead");
        found.push_range(&file.place, site.range(operand), message);
    }
}

fn nan_library<'file>(
    file: &FileContext<'file>,
    (site, node): (Site<'file>, NodeId),
) -> Option<&'static str> {
    let name = file
        .semantic
        .qualified_names(file.ast, site.place(node))
        .pop()?;
    if name.is("math.nan") {
        return Some("math");
    }
    let is_numpy = ["numpy.nan", "numpy.NAN", "numpy.NaN"]
        .iter()
        .any(|path| name.is(path));
    is_numpy.then_some("np")
}

fn is_nan_float<'file>(file: &FileContext<'file>, (site, node): (Site<'file>, NodeId)) -> bool {
    let Some(call) = call_arguments::call(site.ast, node) else {
        return false;
    };
    let ([argument], []) = (call.args, call.keywords) else {
        return false;
    };
    let is_nan = constant_values::text(site.ast, *argument).is_some_and(|text| {
        let text = text.trim();
        ["nan", "+nan", "-nan"]
            .iter()
            .any(|spelling| text.eq_ignore_ascii_case(spelling))
    });
    if !is_nan {
        return false;
    }
    let name = star_builtins::name_at(file, site, call.func);
    name.is_some_and(|name| name.is("builtins.float"))
}
