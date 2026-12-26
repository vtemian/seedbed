use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use super::type_vars::{self, Referenced};
use crate::diagnostic::Diagnostics;
use crate::ruff::{target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_PEP695_GENERIC_CLASS: Rule = Rule {
    name: "non-pep695-generic-class",
    summary: "a generic class that subclasses Generic",
    advice: "declare type parameters on the class",
    origin: Origin::Ruff("UP046"),
    exempt_roles: &[],
    check: Check::File(check_classes),
};

pub(super) const NON_PEP695_GENERIC_FUNCTION: Rule = Rule {
    name: "non-pep695-generic-function",
    summary: "a generic function without type parameters",
    advice: "declare type parameters on the function",
    origin: Origin::Ruff("UP047"),
    exempt_roles: &[],
    check: Check::File(check_functions),
};

fn check_classes(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 12) {
        return;
    }
    for class in file.ast.of_kind(NodeType::ClassDef) {
        check_class(file, class, found);
    }
}

fn check_class(file: &FileContext<'_>, class: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let NodeKind::Stmt(Stmt::ClassDef {
        name,
        bases,
        type_params,
        ..
    }) = ast.kind(class)
    else {
        return;
    };
    if type_params.len > 0 || type_vars::is_nested(file, class) {
        return;
    }
    let bases = ast.list(*bases);
    let generic = bases.iter().enumerate().find_map(|(at, base)| {
        let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(*base) else {
            return None;
        };
        typing_places::is_typing(file, Place::file(*value), "Generic")
            .then_some((at, *base, *slice))
    });
    let Some((at, base, slice)) = generic else {
        return;
    };
    if at + 1 == bases.len() && !can_be_parameters(file, slice, ast.range(class).start) {
        return;
    }
    let message = format!(
        "generic class `{}` uses `Generic` subclass instead of type parameters",
        ast.identifier(*name)
    );
    found.push(file, base, message);
}

fn can_be_parameters(file: &FileContext<'_>, slice: NodeId, before: usize) -> bool {
    let mut referenced = Referenced::new();
    referenced.read(file, (slice, before));
    if referenced.skipped {
        return true;
    }
    let variables = &referenced.variables;
    !variables.is_empty()
        && type_vars::is_supported(variables)
        && type_vars::are_distinct(variables)
}

fn check_functions(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 12) {
        return;
    }
    for function in file.ast.functions() {
        check_function(file, function, found);
    }
}

fn check_function(file: &FileContext<'_>, function: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            name,
            args,
            type_params,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name,
            args,
            type_params,
            ..
        },
    ) = ast.kind(function)
    else {
        return;
    };
    if type_params.len > 0 || type_vars::is_nested(file, function) {
        return;
    }
    let mut referenced = Referenced::new();
    let before = ast.range(function).start;
    for annotation in annotations(ast, *args) {
        referenced.read(file, (annotation, before));
    }
    referenced.keep_first_of_each_name();
    if referenced.variables.is_empty() || !type_vars::is_supported(&referenced.variables) {
        return;
    }
    let range = TextRange {
        start: name.start,
        end: parameters_end(ast, name.end),
    };
    let message = format!(
        "generic function `{}` should use type parameters",
        ast.identifier(*name)
    );
    found.push_range(&file.place, range, message);
}

fn annotations(ast: &Ast, arguments: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    ast.children(arguments).filter_map(move |parameter| {
        ast.children(parameter)
            .find(|child| ast.field(*child) == Some(Field::Annotation))
    })
}

fn parameters_end(ast: &Ast, from: usize) -> usize {
    let tokens = ast.tokens();
    let at = tokens.partition_point(|token| token.range.start < from);
    let mut depth = 0_usize;
    for token in &tokens[at..] {
        if token.kind == TokenKind::Lpar {
            depth += 1;
        } else if token.kind == TokenKind::Rpar {
            if depth <= 1 {
                return token.range.end;
            }
            depth -= 1;
        }
    }
    from
}
