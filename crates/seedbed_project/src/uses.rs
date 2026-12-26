use std::collections::HashSet;

use seedbed_python::{
    Alias, Expr, ExprContext, IdentifierList, Keyword, NodeId, NodeKind, Operator, Pattern, Stmt,
    TextRange,
};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{BindingKind, Import, ReferenceKind, Semantic};

use crate::library::READ_BY_LIBRARIES;

const FUTURE: &str = "__future__";

pub(crate) fn names_read(ast: &Ast, semantic: &Semantic) -> HashSet<String> {
    let mut names = HashSet::new();
    for (_, reference) in semantic.references() {
        if reference.kind == ReferenceKind::Augmented {
            continue;
        }
        let tree = semantic.tree(ast, reference.place);
        if let NodeKind::Expr(Expr::Name { id, .. }) = tree.kind(reference.place.node) {
            names.insert(tree.identifier(*id).into_owned());
        }
    }
    in_tree(ast, &mut names);
    for (_, quoted) in semantic.quoted() {
        in_tree(quoted.annotation.ast(), &mut names);
    }
    for text in semantic.forward_texts(ast) {
        let tree = text.ast();
        in_tree(tree, &mut names);
        names.extend(tree.of_kind(NodeType::Name).filter_map(|node| {
            let NodeKind::Expr(Expr::Name { id, .. }) = tree.kind(node) else {
                return None;
            };
            Some(tree.identifier(*id).into_owned())
        }));
    }
    let exports = semantic.exports(ast);
    let exported = exports.into_iter().flat_map(|exports| exports.names);
    names.extend(exported.map(|export| export.name));
    in_libraries(semantic, &mut names);
    names
}

fn in_libraries(semantic: &Semantic, names: &mut HashSet<String>) {
    let imports = semantic.bindings().filter_map(|(_, binding)| {
        let BindingKind::Import(id) = binding.kind else {
            return None;
        };
        match semantic.import(id) {
            Import::Module { path, .. } => Some(path.as_str()),
            Import::Member { level, module, .. } => module.as_deref().filter(|_| *level == 0),
        }
    });
    let stars = semantic.star_imports();
    let stars = stars.filter_map(|star| star.module.as_deref().filter(|_| star.level == 0));
    let libraries: HashSet<&str> = imports
        .chain(stars)
        .filter_map(|module| module.split('.').next())
        .collect();
    let read = READ_BY_LIBRARIES
        .iter()
        .filter(|(library, _)| libraries.contains(library));
    let read = read.flat_map(|(_, read)| read.iter());
    names.extend(read.map(|name| (*name).to_owned()));
}

fn in_tree(ast: &Ast, names: &mut HashSet<String>) {
    for node in ast.nodes() {
        if let NodeKind::Alias(alias) = ast.kind(node) {
            names.extend(renamed(ast, node, alias));
        } else if let NodeKind::Pattern(Pattern::MatchClass { kwd_attrs, .. }) = ast.kind(node) {
            let attributes = identifiers(ast, *kwd_attrs).iter();
            names.extend(attributes.map(|name| ast.identifier(*name).into_owned()));
        } else if let NodeKind::Expr(expression) = ast.kind(node) {
            in_expression(ast, node, expression, names);
        }
    }
}

fn renamed(ast: &Ast, node: NodeId, alias: &Alias) -> Option<String> {
    alias.asname?;
    if let NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(module),
        ..
    }) = ast.kind(ast.parent(node)?)
        && ast.identifier(*module) == FUTURE
    {
        return None;
    }
    Some(ast.identifier(alias.name).into_owned())
}

fn identifiers(ast: &Ast, list: IdentifierList) -> &[TextRange] {
    let bounds = usize::try_from(list.start).and_then(|start| {
        let len = usize::try_from(list.len)?;
        Ok(start..start + len)
    });
    let names = bounds.ok().and_then(|at| ast.tree().identifiers.get(at));
    names.unwrap_or_default()
}

fn in_expression(ast: &Ast, node: NodeId, expression: &Expr, names: &mut HashSet<String>) {
    if let Expr::Attribute {
        attr,
        ctx: ExprContext::Load,
        ..
    } = expression
    {
        names.insert(ast.identifier(*attr).into_owned());
    } else if let Expr::BinOp {
        left,
        op: Operator::Mod,
        right,
    } = expression
        && let Some(Constant::Text(text)) = ast.constant(*left)
        && is_locals(ast, *right)
    {
        percent_names(&text, names);
    } else if let Expr::Call { func, .. } = expression {
        in_call(ast, node, *func, names);
    }
}

fn in_call(ast: &Ast, call: NodeId, function: NodeId, names: &mut HashSet<String>) {
    if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(function) {
        let positional = ast
            .children(call)
            .filter(|child| matches!(ast.kind(*child), NodeKind::Expr(_)));
        let arguments: Vec<NodeId> = positional.skip(1).take(4).collect();
        let reads = match ast.identifier(*id).as_ref() {
            "getattr" => arguments.len() == 2 || arguments.len() == 3,
            "hasattr" => arguments.len() == 2,
            _ => false,
        };
        let name = arguments.get(1).filter(|_| reads);
        if let Some(Constant::Text(name)) = name.and_then(|name| ast.constant(*name)) {
            names.insert(name.into_owned());
        }
        return;
    }
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(function) else {
        return;
    };
    if ast.identifier(*attr) != "format" {
        return;
    }
    let takes_locals = ast.children(call).any(|child| {
        matches!(ast.kind(child), NodeKind::Keyword(Keyword { arg: None, value })
            if is_locals(ast, *value))
    });
    if let Some(Constant::Text(text)) = ast.constant(*value)
        && takes_locals
    {
        format_names(&text, names);
    }
}

fn is_locals(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
        return false;
    };
    let is_named = matches!(ast.kind(*func), NodeKind::Expr(Expr::Name { id, .. })
        if ast.identifier(*id) == "locals");
    is_named && ast.children(node).count() == 1
}

fn percent_names(text: &str, names: &mut HashSet<String>) {
    for piece in text.split("%(").skip(1) {
        if let Some((name, _)) = piece.split_once(')')
            && is_word(name)
        {
            names.insert(name.to_owned());
        }
    }
}

fn format_names(text: &str, names: &mut HashSet<String>) {
    let mut depth = 0_usize;
    let mut field = String::new();
    let mut characters = text.chars().peekable();
    while let Some(character) = characters.next() {
        if depth == 0 {
            if character == '{' && characters.next_if_eq(&'{').is_none() {
                depth = 1;
                field.clear();
            }
            continue;
        }
        match character {
            '{' => depth += 1,
            '}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            field_names(&field, names);
        } else {
            field.push(character);
        }
    }
}

fn field_names(field: &str, names: &mut HashSet<String>) {
    let end = field.find(['!', ':']).unwrap_or(field.len());
    let path = field.get(..end).unwrap_or_default();
    for part in path.split('.') {
        let name = part.split('[').next().unwrap_or_default();
        if is_word(name) && !name.starts_with(char::is_numeric) {
            names.insert(name.to_owned());
        }
    }
}

fn is_word(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|character| character == '_' || character.is_alphanumeric())
}
