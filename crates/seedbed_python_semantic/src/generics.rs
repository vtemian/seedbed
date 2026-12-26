use std::collections::HashSet;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::latest::Tree;
use crate::typing::{Reading, Readings};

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
enum Form {
    Literal,
    Generic,
    Annotated,
    TypedDict,
}

pub(crate) fn read(tree: Tree<'_>, found: &mut Readings<'_>) {
    let stored = stored(tree.ast);
    for node in tree.ast.of_kind(NodeType::Subscript) {
        if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = tree.ast.kind(node)
            && !stored.contains(&node.0)
        {
            if let Some(form) = form(tree, *value) {
                read_slice(tree, (form, *slice), found);
            } else if tree.is_type(node) && is_class_base(tree.ast, node) {
                found.add(tree, *slice, Reading::Value);
            } else if is_misread(tree, (node, *value, *slice)) {
                found.add(tree, *slice, Reading::AsAround);
            }
        }
    }
}

fn is_class_base(ast: &Ast, node: NodeId) -> bool {
    ast.field(node) == Some(Field::Bases)
}

fn is_misread(tree: Tree<'_>, (node, value, slice): (NodeId, NodeId, NodeId)) -> bool {
    let is_guessed = tree.is_type(node)
        && (!tree.is_type(slice) || tree.is_literal(slice) && !tree.is_literal(node));
    is_guessed || tree.unread.is_some() || is_special(tree.ast, value)
}

fn is_special(ast: &Ast, value: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Name { id, .. } | Expr::Attribute { attr: id, .. }) =
        ast.kind(value)
    {
        return matches!(&*ast.identifier(*id), "Literal" | "Annotated");
    }
    false
}

fn read_slice(tree: Tree<'_>, (form, slice): (Form, NodeId), found: &mut Readings<'_>) {
    let mut add = Vec::new();
    match (form, tree.ast.kind(slice)) {
        (Form::Generic, _) => add.push((slice, Reading::Type)),
        (Form::Literal, _) => add.push((slice, Reading::Literal)),
        (Form::Annotated, NodeKind::Expr(Expr::Tuple { elts, .. })) => {
            let elements = tree.ast.list(*elts).iter().enumerate();
            add.extend(elements.map(|(at, element)| (*element, type_or_value(at == 0))));
        }
        (Form::Annotated, _) => {}
        (Form::TypedDict, NodeKind::Expr(Expr::Dict { keys, values })) => {
            let keys = tree.ast.optional_list(*keys);
            let values = tree.ast.list(*values);
            add.extend(keys.iter().flatten().map(|key| (*key, Reading::Value)));
            let pairs = keys.iter().zip(values);
            add.extend(pairs.map(|(key, value)| (*value, type_or_value(key.is_some()))));
        }
        (Form::TypedDict, _) => add.push((slice, Reading::Value)),
    }
    for (node, reading) in add {
        found.add(tree, node, reading);
    }
}

fn type_or_value(is_type: bool) -> Reading {
    if is_type {
        return Reading::Type;
    }
    Reading::Value
}

fn stored(ast: &Ast) -> HashSet<u32> {
    let mut stored = HashSet::new();
    let mut waiting: Vec<NodeId> = ast
        .of_kind(NodeType::Subscript)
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

fn form(tree: Tree<'_>, value: NodeId) -> Option<Form> {
    let name = tree.name(value)?;
    let (module, member) = name.path.rsplit_once('.')?;
    if !name.is(&name.path) {
        return None;
    }
    let is_typing = matches!(module, "typing" | "typing_extensions");
    match member {
        "Literal" if is_typing => Some(Form::Literal),
        "Annotated" if is_typing => Some(Form::Annotated),
        "TypedDict" if is_typing => Some(Form::TypedDict),
        _ => is_generic(module, member).then_some(Form::Generic),
    }
}

fn is_generic(module: &str, member: &str) -> bool {
    GENERICS.iter().any(|(generic, members)| {
        *generic == module && members.split(' ').any(|generic| generic == member)
    })
}
