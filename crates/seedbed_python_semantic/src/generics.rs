use std::collections::HashSet;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};

use crate::Semantic;
use crate::scope::Place;

const GENERICS: &[(&str, &str)] = &[
    (
        "builtins",
        "dict frozendict frozenset list set slice tuple type",
    ),
    (
        "collections",
        "ChainMap Counter OrderedDict defaultdict deque",
    ),
    (
        "collections.abc",
        "AsyncGenerator AsyncIterable AsyncIterator Awaitable ByteString Callable Collection \
         Container Coroutine Generator ItemsView Iterable Iterator KeysView Mapping MappingView \
         MutableMapping MutableSequence MutableSet Reversible Sequence Set ValuesView",
    ),
    (
        "contextlib",
        "AbstractAsyncContextManager AbstractContextManager",
    ),
    ("re", "Match Pattern"),
    (
        "typing",
        "ChainMap Counter OrderedDict Match Pattern AbstractSet AsyncContextManager AsyncGenerator \
         AsyncIterator Awaitable BinaryIO ByteString Callable ClassVar Collection Concatenate \
         Container ContextManager Coroutine DefaultDict Deque Dict Final FrozenSet Generator \
         Generic IO ItemsView Iterable Iterator KeysView List Mapping MutableMapping \
         MutableSequence MutableSet Optional Reversible Sequence Set TextIO Tuple Type TypeForm \
         TypeGuard TypeIs Union Unpack ValuesView",
    ),
    ("typing.io", "BinaryIO IO TextIO"),
    ("typing.re", "Match Pattern"),
    (
        "typing_extensions",
        "ChainMap Counter AsyncContextManager AsyncGenerator AsyncIterable AsyncIterator \
         Awaitable ClassVar Concatenate ContextManager Coroutine DefaultDict Deque Type TypeForm \
         TypeGuard TypeIs",
    ),
    ("weakref", "WeakKeyDictionary WeakSet WeakValueDictionary"),
];

#[derive(Clone, Copy)]
enum Slice {
    Generic,
    Annotated,
    TypedDict,
}

pub(crate) fn types(model: &Semantic, ast: &Ast) -> Vec<u32> {
    let holding = holding_text(ast);
    if holding.is_empty() {
        return Vec::new();
    }
    let stored = stored(ast);
    let mut found = Vec::new();
    for node in ast.nodes() {
        if let NodeKind::Expr(Expr::Subscript {
            value,
            slice,
            ctx: ExprContext::Load,
        }) = ast.kind(node)
            && holding.contains(&slice.0)
            && !stored.contains(&node.0)
        {
            found.extend(sliced(model, ast, *value, *slice));
        }
        if let NodeKind::Stmt(Stmt::ClassDef {
            bases, keywords, ..
        }) = ast.kind(node)
            && holding.contains(&node.0)
            && is_typed_dict(model, ast, ast.list(*bases))
        {
            found.extend(extra_items(ast, ast.list(*keywords)));
        }
    }
    found
}

fn is_typed_dict(model: &Semantic, ast: &Ast, bases: &[NodeId]) -> bool {
    bases
        .iter()
        .any(|base| matches!(slice_of(model, ast, *base), Some(Slice::TypedDict)))
}

fn holding_text(ast: &Ast) -> HashSet<u32> {
    let mut holding = HashSet::new();
    for node in ast.nodes() {
        if !matches!(ast.constant(node), Some(Constant::Text(_))) {
            continue;
        }
        let mut at = Some(node);
        while let Some(node) = at {
            if matches!(ast.kind(node), NodeKind::Expr(Expr::Call { .. }))
                || !holding.insert(node.0)
            {
                break;
            }
            at = ast.parent(node);
        }
    }
    holding
}

fn stored(ast: &Ast) -> HashSet<u32> {
    let mut stored = HashSet::new();
    let mut waiting: Vec<NodeId> = ast
        .nodes()
        .filter(|node| {
            matches!(
                ast.kind(*node),
                NodeKind::Expr(Expr::Subscript {
                    ctx: ExprContext::Store | ExprContext::Del,
                    ..
                })
            )
        })
        .collect();
    while let Some(node) = waiting.pop() {
        if stored.insert(node.0) {
            waiting.extend(ast.children(node));
        }
    }
    stored
}

fn slice_of(model: &Semantic, ast: &Ast, value: NodeId) -> Option<Slice> {
    if !matches!(
        ast.kind(value),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    ) {
        return None;
    }
    let names = model.qualified_names(ast, Place::file(value));
    names.iter().find_map(|name| {
        let (module, member) = name.path.rsplit_once('.')?;
        if !name.is(&name.path) {
            return None;
        }
        let is_typing = matches!(module, "typing" | "typing_extensions");
        match member {
            "Annotated" if is_typing => Some(Slice::Annotated),
            "TypedDict" if is_typing => Some(Slice::TypedDict),
            _ => is_generic(module, member).then_some(Slice::Generic),
        }
    })
}

fn is_generic(module: &str, member: &str) -> bool {
    GENERICS.iter().any(|(generic, members)| {
        *generic == module && members.split(' ').any(|generic| generic == member)
    })
}

fn sliced(model: &Semantic, ast: &Ast, value: NodeId, slice: NodeId) -> Vec<u32> {
    match slice_of(model, ast, value) {
        None => Vec::new(),
        Some(Slice::Generic) => vec![slice.0],
        Some(Slice::Annotated) => first_of_tuple(ast, slice),
        Some(Slice::TypedDict) => values_of_dict(ast, slice),
    }
}

fn first_of_tuple(ast: &Ast, node: NodeId) -> Vec<u32> {
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) else {
        return Vec::new();
    };
    ast.list(*elts).iter().take(1).map(|node| node.0).collect()
}

fn values_of_dict(ast: &Ast, node: NodeId) -> Vec<u32> {
    let NodeKind::Expr(Expr::Dict { values, .. }) = ast.kind(node) else {
        return Vec::new();
    };
    ast.list(*values).iter().map(|node| node.0).collect()
}

fn extra_items(ast: &Ast, keywords: &[NodeId]) -> Vec<u32> {
    keywords
        .iter()
        .filter_map(|keyword| {
            let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
                return None;
            };
            let name = ast.identifier(keyword.arg?);
            (name == "extra_items").then_some(keyword.value.0)
        })
        .collect()
}
