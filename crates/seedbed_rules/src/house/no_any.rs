use std::cell::LazyCell;
use std::collections::{BTreeMap, HashSet};

use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::house::annotation::{Model, Typing, child_in, last_name, text_holds};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ANY: &str = "Any";
const TYPE_CALLS: [&str; 5] = ["cast", "ForwardRef", "TypeAdapter", "TypeVar", "NewType"];
const MESSAGE: &str = "Any switches the type checker off for this value. Name the record (a model or dataclass) or write `dict[str, object]` for unparsed JSON";

pub(crate) const NO_ANY: Rule = Rule {
    name: "no-any",
    summary: "Any, written out or quoted in a type",
    advice: "name the record or use dict[str, object] for unparsed JSON",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let typing = Typing::new(file);
    let types = LazyCell::new(|| {
        let arguments = type_arguments(file);
        typing.type_positions(ast, Model::Known(None), |node| {
            arguments.contains(&node.0) || opens_type(file, node)
        })
    });
    let mut lines = BTreeMap::new();
    for node in ast.of_kinds(&[
        NodeType::Alias,
        NodeType::Name,
        NodeType::Attribute,
        NodeType::Constant,
    ]) {
        let quoted =
            text_holds(ast, node, &[ANY]) && types.contains(node) && quotes_any(&typing, node);
        if quoted || is_any(ast, node) {
            let line = file.place.lines.position(ast.range(node).start).line;
            lines.entry(line).or_insert(node);
        }
    }
    for node in lines.into_values() {
        report(file, node, found);
    }
}

fn report(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let message = MESSAGE.to_owned();
    match file.ast.enclosing_dotted_name(node) {
        Some(owner) => found.push_named(file, node, &owner, message),
        None => found.push(file, node, message),
    }
}

fn is_any(ast: &Ast, node: NodeId) -> bool {
    if let NodeKind::Alias(alias) = ast.kind(node) {
        let renamed = alias.asname.is_some_and(|name| ast.identifier(name) != ANY);
        return renamed && ast.identifier(alias.name) == ANY;
    }
    last_name(ast, node).is_some_and(|name| name == ANY)
}

fn quotes_any(typing: &Typing<'_>, node: NodeId) -> bool {
    let mut quotes = false;
    typing.walk_quoted(node, &[ANY], |inner, node| {
        quotes |= is_any(inner, node);
    });
    quotes
}

fn opens_type(file: &FileContext<'_>, node: NodeId) -> bool {
    match file.ast.field(node) {
        Some(Field::Annotation | Field::Returns | Field::Slice) => true,
        Some(Field::Value) => file
            .ast
            .parent(node)
            .is_some_and(|parent| is_alias_value(file, parent)),
        Some(_) | None => false,
    }
}

fn is_alias_value(file: &FileContext<'_>, statement: NodeId) -> bool {
    let kind = file.ast.kind(statement);
    if matches!(kind, NodeKind::Stmt(Stmt::TypeAlias { .. })) {
        return true;
    }
    matches!(kind, NodeKind::Stmt(Stmt::AnnAssign { .. }))
        && child_in(file.ast, statement, Field::Annotation)
            .is_some_and(|hint| called(file, hint).as_deref() == Some("TypeAlias"))
}

fn type_arguments(file: &FileContext<'_>) -> HashSet<u32> {
    let mut found = HashSet::new();
    for node in file.ast.of_kind(NodeType::Call) {
        let NodeKind::Expr(Expr::Call { func, args, .. }) = file.ast.kind(node) else {
            continue;
        };
        let Some(name) = called(file, *func) else {
            continue;
        };
        let alias = name == "TypeAliasType";
        if !alias && !TYPE_CALLS.contains(&name.as_str()) {
            continue;
        }
        let positional = file.ast.list(*args);
        let skipped = usize::from(alias);
        let taken = if alias { 1 } else { positional.len() };
        found.extend(positional.iter().skip(skipped).take(taken).map(|id| id.0));
        let keywords = file
            .ast
            .children(node)
            .filter(|child| is_type_keyword(file.ast, *child, alias));
        found.extend(keywords.map(|id| id.0));
    }
    found
}

fn is_type_keyword(ast: &Ast, node: NodeId, alias: bool) -> bool {
    let NodeKind::Keyword(keyword) = ast.kind(node) else {
        return false;
    };
    !alias
        || keyword
            .arg
            .is_some_and(|arg| ast.identifier(arg) == "value")
}

fn called(file: &FileContext<'_>, node: NodeId) -> Option<String> {
    let written = last_name(file.ast, node)?;
    if written == "TypeAlias" || written == "TypeAliasType" || TYPE_CALLS.contains(&&*written) {
        return Some(written.into_owned());
    }
    let qualified = file.semantic.qualified_name(file.ast, Place::file(node));
    let last = qualified.and_then(|name| name.path.rsplit('.').next().map(str::to_owned));
    Some(last.unwrap_or_else(|| written.into_owned()))
}
