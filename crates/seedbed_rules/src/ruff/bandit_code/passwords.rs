use std::borrow::Cow;

use seedbed_python::{Arguments, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const HARDCODED_PASSWORD_STRING: Rule = Rule {
    name: "hardcoded-password-string",
    summary: "a password written as a string",
    advice: "read secrets from the environment or a secret store",
    origin: Origin::Ruff("S105"),
    exempt_roles: &[],
    check: Check::File(check_hardcoded_password_string),
};

pub(super) const HARDCODED_PASSWORD_FUNC_ARG: Rule = Rule {
    name: "hardcoded-password-func-arg",
    summary: "a password written as a call argument",
    advice: "read secrets from the environment or a secret store",
    origin: Origin::Ruff("S106"),
    exempt_roles: &[],
    check: Check::File(check_hardcoded_password_func_arg),
};

pub(super) const HARDCODED_PASSWORD_DEFAULT: Rule = Rule {
    name: "hardcoded-password-default",
    summary: "a password written as a parameter default",
    advice: "read secrets from the environment or a secret store",
    origin: Origin::Ruff("S107"),
    exempt_roles: &[],
    check: Check::File(check_hardcoded_password_default),
};

fn check_hardcoded_password_string(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Assign, NodeType::AnnAssign]) {
        check_assignment(file, node, found);
    }
    for site in sites::of_kind(file, NodeType::Compare) {
        check_comparison(file, site, found);
    }
}

fn check_assignment(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let Some((value, targets)) = assignment(ast, node) else {
        return;
    };
    if !constant_values::is_filled_text(ast, value) {
        return;
    }
    if let Some(name) = targets
        .iter()
        .find_map(|target| password_target(ast, *target))
    {
        found.push(file, value, assigned_message(&name));
    }
}

fn assignment(ast: &Ast, node: NodeId) -> Option<(NodeId, &[NodeId])> {
    let kind = ast.kind(node);
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind {
        return Some((*value, ast.list(*targets)));
    }
    if let NodeKind::Stmt(Stmt::AnnAssign {
        target,
        value: Some(value),
        ..
    }) = kind
    {
        return Some((*value, std::slice::from_ref(target)));
    }
    None
}

fn check_comparison(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let NodeKind::Expr(Expr::Compare {
        left, comparators, ..
    }) = ast.kind(site.node)
    else {
        return;
    };
    let Some(name) = password_target(ast, *left) else {
        return;
    };
    for comparator in ast.list(*comparators) {
        if constant_values::is_filled_text(ast, *comparator) {
            found.push_range(
                &file.place,
                site.range(*comparator),
                assigned_message(&name),
            );
        }
    }
}

fn assigned_message(name: &str) -> String {
    format!(
        "possible hardcoded password assigned to: \"{}\"",
        name.escape_debug()
    )
}

fn password_target(ast: &Ast, target: NodeId) -> Option<Cow<'_, str>> {
    let name = target_name(ast, target)?;
    is_password_name(&name).then_some(name)
}

fn target_name(ast: &Ast, target: NodeId) -> Option<Cow<'_, str>> {
    let kind = ast.kind(target);
    if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        return Some(ast.identifier(*id));
    }
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind {
        return Some(ast.identifier(*attr));
    }
    if let NodeKind::Expr(Expr::Subscript { slice, .. }) = kind {
        return constant_values::text(ast, *slice);
    }
    None
}

fn is_password_name(name: &str) -> bool {
    name.split('_').any(is_password_word)
}

fn is_password_word(word: &str) -> bool {
    let word: String = word.chars().map(folded).collect();
    if matches!(
        word.as_str(),
        "pass" | "passphrase" | "pwd" | "token" | "secret" | "secrete"
    ) {
        return true;
    }
    let Some(rest) = word.strip_prefix("pas") else {
        return false;
    };
    let Some(rest) = rest.trim_start_matches('s').strip_prefix('w') else {
        return false;
    };
    let rest = rest.strip_prefix('o').unwrap_or(rest);
    rest.strip_prefix('r').unwrap_or(rest) == "d"
}

fn folded(character: char) -> char {
    match character {
        '\u{17f}' => 's',
        '\u{212a}' => 'k',
        _ => character.to_ascii_lowercase(),
    }
}

fn check_hardcoded_password_func_arg(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Keyword) {
        let ast = site.ast;
        let node = site.node;
        let Some((Some(arg), value)) = call_arguments::keyword_parts(ast, node) else {
            continue;
        };
        let is_in_call = ast
            .parent(node)
            .is_some_and(|parent| call_arguments::call(ast, parent).is_some());
        let name = ast.identifier(arg);
        if is_in_call && constant_values::is_filled_text(ast, value) && is_password_name(&name) {
            let message = format!(
                "possible hardcoded password assigned to argument: \"{}\"",
                name.escape_debug()
            );
            found.push_range(&file.place, site.range(node), message);
        }
    }
}

fn check_hardcoded_password_default(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in ast.of_kind(NodeType::Arguments) {
        let is_of_function = ast.parent(node).is_some_and(|parent| {
            matches!(
                ast.kind(parent),
                NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
            )
        });
        if let NodeKind::Arguments(arguments) = ast.kind(node)
            && is_of_function
        {
            check_defaults(file, arguments, found);
        }
    }
}

fn check_defaults(file: &FileContext<'_>, arguments: &Arguments, found: &mut Diagnostics) {
    let ast = file.ast;
    let defaults = ast.list(arguments.defaults);
    let positional = ast
        .list(arguments.posonlyargs)
        .iter()
        .chain(ast.list(arguments.args));
    let count = ast.list(arguments.posonlyargs).len() + ast.list(arguments.args).len();
    let defaulted = positional.skip(count.saturating_sub(defaults.len()));
    for (parameter, default) in defaulted.zip(defaults) {
        check_default(file, (*parameter, *default), found);
    }
    let keyword_only = ast.list(arguments.kwonlyargs);
    let keyword_defaults = ast.optional_list(arguments.kw_defaults);
    for (parameter, default) in keyword_only.iter().zip(keyword_defaults) {
        if let Some(default) = default {
            check_default(file, (*parameter, *default), found);
        }
    }
}

fn check_default(
    file: &FileContext<'_>,
    (parameter, default): (NodeId, NodeId),
    found: &mut Diagnostics,
) {
    let NodeKind::Arg(arg) = file.ast.kind(parameter) else {
        return;
    };
    let name = file.ast.identifier(arg.arg);
    if constant_values::is_filled_text(file.ast, default) && is_password_name(&name) {
        let message = format!(
            "possible hardcoded password assigned to function default: \"{}\"",
            name.escape_debug()
        );
        found.push(file, default, message);
    }
}
