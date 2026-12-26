use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::comparable;
use crate::ruff::seen_name::{self, When};
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DUPLICATE_CLASS_FIELD_DEFINITION: Rule = Rule {
    name: "duplicate-class-field-definition",
    summary: "a class field defined twice",
    advice: "keep one definition of the field",
    origin: Origin::Ruff("PIE794"),
    exempt_roles: &[],
    check: Check::File(check_fields),
};

pub(super) const NON_UNIQUE_ENUMS: Rule = Rule {
    name: "non-unique-enums",
    summary: "an enum member with a repeated value",
    advice: "give every member its own value",
    origin: Origin::Ruff("PIE796"),
    exempt_roles: &[],
    check: Check::File(check_enums),
};

fn check_fields(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for class in ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = ast.kind(class) else {
            continue;
        };
        let mut seen = HashSet::new();
        for statement in ast.list(*body) {
            let Some((name, value)) = field(ast, *statement) else {
                continue;
            };
            let name = ast.identifier(name);
            if value.is_some_and(|value| mentions(ast, value, &name)) {
                continue;
            }
            if !seen.insert(name.clone()) {
                let message = format!("class field {name} is defined multiple times");
                found.push_range(&file.place, ast.range(*statement), message);
            }
        }
    }
}

fn field(ast: &Ast, statement: NodeId) -> Option<(TextRange, Option<NodeId>)> {
    let (target, value) = assigned(ast, statement)?;
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return None;
    };
    Some((*id, value))
}

fn assigned(ast: &Ast, statement: NodeId) -> Option<(NodeId, Option<NodeId>)> {
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::AnnAssign { target, value, .. }) = kind {
        return Some((*target, *value));
    }
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind else {
        return None;
    };
    let [target] = ast.list(*targets) else {
        return None;
    };
    Some((*target, Some(*value)))
}

fn mentions(ast: &Ast, value: NodeId, name: &str) -> bool {
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node)
            && ast.identifier(*id) == name
        {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn check_enums(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for class in ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { bases, body, .. }) = ast.kind(class) else {
            continue;
        };
        let is_enum = ast.list(*bases).iter().any(|base| {
            seen_name::qualified_name_when(file, Place::file(*base), When::After(class))
                .is_some_and(|name| name.is("enum.Enum"))
        });
        if is_enum {
            check_members(file, ast.list(*body), found);
        }
    }
}

fn check_members(file: &FileContext<'_>, body: &[NodeId], found: &mut Diagnostics) {
    let ast = file.ast;
    let is_stub = target_version::is_stub(file);
    let mut seen: HashMap<u64, Vec<NodeId>> = HashMap::new();
    for statement in body {
        let NodeKind::Stmt(Stmt::Assign { value, .. }) = ast.kind(*statement) else {
            continue;
        };
        if is_automatic(file, *value) || is_stub && is_unknown(file, *value) {
            continue;
        }
        let alike = seen.entry(fingerprint(ast, *value)).or_default();
        if alike
            .iter()
            .any(|other| comparable::same(ast, *other, *value))
        {
            let message = format!("duplicate enum value {}", ast.text(ast.range(*value)));
            found.push_range(&file.place, ast.range(*statement), message);
        } else {
            alike.push(*value);
        }
    }
}

fn is_automatic(file: &FileContext<'_>, value: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = file.ast.kind(value) {
        return file
            .ast
            .list(*elts)
            .iter()
            .any(|element| is_auto_call(file, *element));
    }
    is_auto_call(file, value)
}

fn is_auto_call(file: &FileContext<'_>, node: NodeId) -> bool {
    matches!(
        file.ast.kind(node),
        NodeKind::Expr(Expr::Call { func, .. }) if seen_name::is_any(file, Place::file(*func), &["enum.auto"])
    )
}

fn is_unknown(file: &FileContext<'_>, value: NodeId) -> bool {
    let ast = file.ast;
    if matches!(ast.constant(value), Some(Constant::Ellipsis)) {
        return true;
    }
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(value)
    else {
        return false;
    };
    let [_, placeholder] = ast.list(*args) else {
        return false;
    };
    keywords.len == 0
        && matches!(ast.constant(*placeholder), Some(Constant::Ellipsis))
        && seen_name::is_any(
            file,
            Place::file(*func),
            &["typing.cast", "typing_extensions.cast"],
        )
}

fn fingerprint(ast: &Ast, value: NodeId) -> u64 {
    let mut hasher = DefaultHasher::new();
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        hash_own(ast, node, &mut hasher);
        let before = waiting.len();
        waiting.extend(ast.children(node));
        (waiting.len() - before).hash(&mut hasher);
    }
    hasher.finish()
}

fn hash_own(ast: &Ast, node: NodeId, hasher: &mut DefaultHasher) {
    let kind = ast.kind(node);
    if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        ast.identifier(*id).hash(hasher);
    } else if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind {
        ast.identifier(*attr).hash(hasher);
    } else if matches!(kind, NodeKind::Expr(Expr::Constant { .. })) {
        hash_constant(ast, node, hasher);
    }
}

fn hash_constant(ast: &Ast, node: NodeId, hasher: &mut DefaultHasher) {
    match ast.constant(node) {
        Some(Constant::Text(text)) => text.hash(hasher),
        Some(Constant::Bytes(bytes)) => bytes.hash(hasher),
        Some(Constant::Integer(integer)) => integer.hash(hasher),
        Some(Constant::Float(number) | Constant::Imaginary(number)) => {
            number.to_bits().hash(hasher);
        }
        Some(Constant::Bool(value)) => value.hash(hasher),
        Some(Constant::None | Constant::Ellipsis) | None => {}
    }
}
