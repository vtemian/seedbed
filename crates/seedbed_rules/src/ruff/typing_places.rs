use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, QualifiedName};

use crate::ruff::seen_name::{self, When};
use crate::run::FileContext;

const TYPING: [&str; 3] = ["typing", "typing_extensions", "_typeshed"];

pub(super) fn places(
    file: &FileContext<'_>,
    kinds: &'static [NodeType],
) -> impl Iterator<Item = Place> {
    let ast = file.ast;
    let semantic = file.semantic;
    let written = std::iter::once(None);
    let quoted = semantic
        .quoted()
        .filter(|(_, quoted)| !quoted.annotation.is_indented())
        .map(|(id, _)| Some(id));
    written.chain(quoted).flat_map(move |quoted| {
        let root = ast.root();
        let tree = semantic.tree(ast, Place { quoted, node: root });
        tree.of_kinds(kinds).map(move |node| Place { quoted, node })
    })
}

pub(super) fn tree<'file>(file: &FileContext<'file>, place: Place) -> &'file Ast {
    file.semantic.tree(file.ast, place)
}

pub(super) fn range(file: &FileContext<'_>, place: Place) -> TextRange {
    match place.quoted {
        Some(quoted) => file.semantic.reported_range(quoted, place.node),
        None => file.ast.range(place.node),
    }
}

pub(super) fn name_of(file: &FileContext<'_>, place: Place) -> Option<QualifiedName> {
    seen_name::qualified_name(file, place)
}

pub(super) fn typing_member(name: &QualifiedName) -> Option<&str> {
    TYPING
        .iter()
        .find_map(|module| name.path.strip_prefix(module)?.strip_prefix('.'))
        .filter(|_| name.is(&name.path))
}

pub(super) fn is_typing(file: &FileContext<'_>, place: Place, member: &str) -> bool {
    may_end_with(file, place, member)
        && name_of(file, place).is_some_and(|name| typing_member(&name) == Some(member))
}

pub(super) fn annotates(
    file: &FileContext<'_>,
    (statement, annotation): (NodeId, NodeId),
    member: &str,
) -> bool {
    is_typing_when(
        file,
        (Place::file(annotation), When::After(statement)),
        member,
    )
}

pub(super) fn is_typing_when(
    file: &FileContext<'_>,
    (place, when): (Place, When),
    member: &str,
) -> bool {
    may_end_with(file, place, member)
        && seen_name::qualified_name_when(file, place, when)
            .is_some_and(|name| typing_member(&name) == Some(member))
}

fn may_end_with(file: &FileContext<'_>, place: Place, member: &str) -> bool {
    let ast = tree(file, place);
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(place.node) {
        return ast.identifier(*attr) == member;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(place.node) else {
        return false;
    };
    let written = &*ast.identifier(*id);
    written == member || file.semantic.imports_member(written, &TYPING, member)
}

pub(super) fn imported_as<'file>(
    file: &FileContext<'file>,
    members: &[&str],
) -> Vec<Cow<'file, str>> {
    imports(file, members).collect()
}

fn imports<'file, 'call>(
    file: &FileContext<'file>,
    members: &'call [&'call str],
) -> impl Iterator<Item = Cow<'file, str>> + use<'file, 'call> {
    let ast: &'file Ast = file.ast;
    ast.of_kind(NodeType::ImportFrom)
        .filter_map(move |import| typing_import(ast, import))
        .flatten()
        .filter_map(move |alias| local_name(ast, *alias, members))
}

fn typing_import(ast: &Ast, import: NodeId) -> Option<&[NodeId]> {
    let NodeKind::Stmt(Stmt::ImportFrom { module, names, .. }) = ast.kind(import) else {
        return None;
    };
    module
        .is_some_and(|module| TYPING.contains(&&*ast.identifier(module)))
        .then(|| ast.list(*names))
}

fn local_name<'file>(ast: &'file Ast, alias: NodeId, members: &[&str]) -> Option<Cow<'file, str>> {
    let NodeKind::Alias(alias) = ast.kind(alias) else {
        return None;
    };
    let written = alias.asname.unwrap_or(alias.name);
    members
        .contains(&&*ast.identifier(alias.name))
        .then(|| ast.identifier(written))
}
