use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Annotation, Ast, NodeType};

use crate::Semantic;
use crate::reference::{Reference, ReferenceKind, Resolution};
use crate::scope::Place;
use crate::typing::{self, TypeTaker};

pub(crate) fn texts(model: &Semantic, ast: &Ast) -> Vec<Annotation> {
    let names = typing::typing_names(model);
    let has_star = typing::has_typing_star(model);
    let mut found = Vec::new();
    add_texts(ast, base_arguments(ast), &mut found);
    if names.is_empty() && !has_star {
        return with_inner(found);
    }
    for reference in &model.references {
        let is_star = has_star && reference.resolution == Resolution::StarImport;
        if reference.kind == ReferenceKind::Load
            && reference.place.quoted.is_none()
            && (is_star || names.contains(&reference.name))
            && let Some((call, function)) = typing::call_of(ast, reference.place.node)
            && let Some(taker) = taker(model, ast, (reference, function))
        {
            add_texts(ast, taker.types_in(ast, call, model.dialect), &mut found);
        }
    }
    with_inner(found)
}

fn base_arguments(ast: &Ast) -> Vec<NodeId> {
    let mut found = Vec::new();
    for class in ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = ast.kind(class) else {
            continue;
        };
        for base in ast.list(*bases) {
            if let NodeKind::Expr(Expr::Subscript { slice, .. }) = ast.kind(*base) {
                found.push(*slice);
            }
        }
    }
    found
}

fn with_inner(mut found: Vec<Annotation>) -> Vec<Annotation> {
    let mut at = 0;
    while let Some(annotation) = found.get(at) {
        let mut inner = Vec::new();
        let tree = annotation.ast();
        add_texts(tree, vec![tree.root()], &mut inner);
        found.extend(inner);
        at += 1;
    }
    found
}

fn taker(
    model: &Semantic,
    ast: &Ast,
    (reference, function): (&Reference, NodeId),
) -> Option<&'static TypeTaker> {
    if reference.resolution == Resolution::StarImport {
        let is_name = function.0 == reference.place.node.0;
        return typing::given_types(model.name(reference.name)).filter(|_| is_name);
    }
    let names = model.qualified_names(ast, Place::file(function));
    names.iter().find_map(|name| {
        let (module, member) = name.path.split_once('.')?;
        typing::given_types(member)
            .filter(|_| typing::is_typing_module(module) && name.is(&name.path))
    })
}

fn add_texts(ast: &Ast, nodes: Vec<NodeId>, found: &mut Vec<Annotation>) {
    let mut waiting = nodes;
    while let Some(node) = waiting.pop() {
        found.extend(ast.quoted_annotation(node));
        let is_call = matches!(ast.kind(node), NodeKind::Expr(Expr::Call { .. }));
        if !is_call {
            waiting.extend(ast.children(node));
        }
    }
}
