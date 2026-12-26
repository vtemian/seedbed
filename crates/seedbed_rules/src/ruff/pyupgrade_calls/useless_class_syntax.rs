use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::resolved_names;
use crate::ruff::seen_name::When;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const USELESS_METACLASS_TYPE: Rule = Rule {
    name: "useless-metaclass-type",
    summary: "__metaclass__ = type, which Python 3 implies",
    advice: "delete the assignment",
    origin: Origin::Ruff("UP001"),
    exempt_roles: &[],
    check: Check::File(check_metaclass),
};

pub(super) const USELESS_OBJECT_INHERITANCE: Rule = Rule {
    name: "useless-object-inheritance",
    summary: "a class that inherits from object",
    advice: "drop object from the bases",
    origin: Origin::Ruff("UP004"),
    exempt_roles: &[],
    check: Check::File(check_object),
};

pub(super) const UNNECESSARY_CLASS_PARENTHESES: Rule = Rule {
    name: "unnecessary-class-parentheses",
    summary: "empty parentheses after a class name",
    advice: "drop the parentheses",
    origin: Origin::Ruff("UP039"),
    exempt_roles: &[],
    check: Check::File(check_parentheses),
};

fn check_metaclass(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in ast.of_kind(NodeType::Assign) {
        let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(node) else {
            continue;
        };
        let [target] = ast.list(*targets) else {
            continue;
        };
        if is_name(ast, *target, "__metaclass__") && is_name(ast, *value, "type") {
            found.push(file, node, "`__metaclass__ = type` is implied".to_owned());
        }
    }
}

fn is_name(ast: &Ast, node: NodeId, name: &str) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name)
}

fn check_object(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, bases, .. }) = site.ast.kind(site.node) else {
            continue;
        };
        for base in site.ast.list(*bases) {
            if is_object(file, site, *base) {
                let name = site.ast.identifier(*name);
                let message = format!("class `{name}` inherits from `object`");
                found.push(file, *base, message);
            }
        }
    }
}

fn is_object(file: &FileContext<'_>, site: Site<'_>, base: NodeId) -> bool {
    resolved_names::is_builtin_when(file, (site.place(base), When::After(site.node)), "object")
}

fn check_parentheses(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef {
            name,
            bases,
            keywords,
            type_params,
            ..
        }) = ast.kind(node)
        else {
            continue;
        };
        if !ast.list(*bases).is_empty() || !ast.list(*keywords).is_empty() {
            continue;
        }
        let last_parameter = ast.list(*type_params).last();
        let after = last_parameter.map_or(*name, |parameter| ast.range(*parameter));
        let Some(range) = opening_parenthesis(ast, after) else {
            continue;
        };
        let message = "unnecessary parentheses after class definition".to_owned();
        found.push_range(&file.place, range, message);
    }
}

fn opening_parenthesis(ast: &Ast, after: TextRange) -> Option<TextRange> {
    let tokens = ast.tokens();
    let start = tokens.partition_point(|token| token.range.start < after.end);
    let token = tokens
        .get(start..)?
        .iter()
        .find(|token| matches!(token.kind, TokenKind::Lpar | TokenKind::Colon))?;
    (token.kind == TokenKind::Lpar).then_some(token.range)
}
