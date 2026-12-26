use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_semantic::{BindingKind, Place, QualifiedName};

use crate::ruff::seen_name::{self, When};
use crate::ruff::{reached_binding, typing_places};
use crate::run::FileContext;

const MUTABLE_CALLS: &[&str] = &[
    ".dict",
    "builtins.dict",
    ".list",
    "builtins.list",
    ".set",
    "builtins.set",
    "collections.ChainMap",
    "collections.Counter",
    "collections.OrderedDict",
    "collections.UserDict",
    "collections.UserList",
    "collections.UserString",
    "collections.defaultdict",
    "collections.deque",
    "weakref.WeakKeyDictionary",
    "weakref.WeakSet",
    "weakref.WeakValueDictionary",
];

const IMMUTABLE_CALLS: &[&str] = &[
    ".bool",
    ".bytes",
    ".complex",
    ".float",
    ".frozendict",
    ".frozenset",
    ".int",
    ".range",
    ".slice",
    ".str",
    ".tuple",
    "datetime.date",
    "datetime.datetime",
    "datetime.time",
    "datetime.timedelta",
    "datetime.timezone",
    "datetime.tzinfo",
    "decimal.Decimal",
    "fractions.Fraction",
    "operator.attrgetter",
    "operator.itemgetter",
    "operator.methodcaller",
    "pathlib.Path",
    "re.compile",
    "types.MappingProxyType",
];

const IMMUTABLE_TYPES: &[&str] = &[
    ".bool",
    ".bytes",
    ".complex",
    ".float",
    ".int",
    ".object",
    ".range",
    ".str",
    "collections.abc.Sized",
    "typing.LiteralString",
    "typing.Sized",
];

const IMMUTABLE_GENERICS: &[&str] = &[
    ".frozendict",
    "builtins.frozendict",
    ".frozenset",
    "builtins.frozenset",
    ".tuple",
    "builtins.tuple",
    "collections.abc.ByteString",
    "collections.abc.Collection",
    "collections.abc.Container",
    "collections.abc.Iterable",
    "collections.abc.Mapping",
    "collections.abc.Reversible",
    "collections.abc.Sequence",
    "collections.abc.Set",
    "typing.AbstractSet",
    "typing.ByteString",
    "typing.Callable",
    "typing.Collection",
    "typing.Container",
    "typing.FrozenSet",
    "typing.Iterable",
    "typing.Literal",
    "typing.Mapping",
    "typing.Never",
    "typing.NoReturn",
    "typing.Reversible",
    "typing.Sequence",
    "typing.Tuple",
];

pub(super) fn is_mutable_value(file: &FileContext<'_>, node: NodeId, when: When) -> bool {
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::Call { func, .. }) = kind {
        return is_mutable_callee(file, (without_subscript(file, Place::file(*func)), when));
    }
    matches!(
        kind,
        NodeKind::Expr(
            Expr::List { .. }
                | Expr::Dict { .. }
                | Expr::Set { .. }
                | Expr::ListComp { .. }
                | Expr::DictComp { .. }
                | Expr::SetComp { .. }
        )
    )
}

pub(super) fn is_mutable_call(path: &str) -> bool {
    MUTABLE_CALLS.contains(&path)
}

pub(super) fn is_immutable_call(path: &str) -> bool {
    IMMUTABLE_CALLS.contains(&path)
}

pub(super) fn is_mutable_callee(file: &FileContext<'_>, (func, when): (Place, When)) -> bool {
    seen_name::qualified_name_when(file, func, when).is_some_and(|name| is_mutable_call(&name.path))
}

pub(super) fn is_immutable_callee(file: &FileContext<'_>, (func, when): (Place, When)) -> bool {
    seen_name::qualified_name_when(file, without_subscript(file, func), when)
        .is_some_and(|name| is_immutable_call(&name.path))
}

pub(super) fn is_immutable_annotation(
    file: &FileContext<'_>,
    annotation: NodeId,
    when: When,
) -> bool {
    let mut waiting = vec![annotation];
    while let Some(node) = waiting.pop() {
        if !is_immutable_part(file, (node, when), &mut waiting) {
            return false;
        }
    }
    true
}

fn is_immutable_part(
    file: &FileContext<'_>,
    (node, when): (NodeId, When),
    waiting: &mut Vec<NodeId>,
) -> bool {
    let named = |node| seen_name::qualified_name_when(file, Place::file(node), when);
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. }) = kind {
        return named(node).is_some_and(|name| {
            is_one_of(&name, IMMUTABLE_TYPES) || is_one_of(&name, IMMUTABLE_GENERICS)
        });
    }
    if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
        return named(*value)
            .is_some_and(|name| is_immutable_subscript(file, &name, *slice, waiting));
    }
    if let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::BitOr,
        right,
    }) = kind
    {
        waiting.extend([*left, *right]);
        return true;
    }
    crate::ruff::literals::is_none(file.ast, node)
}

fn is_immutable_subscript(
    file: &FileContext<'_>,
    name: &QualifiedName,
    slice: NodeId,
    waiting: &mut Vec<NodeId>,
) -> bool {
    if is_one_of(name, IMMUTABLE_GENERICS) {
        return true;
    }
    if name.is("typing.Optional") {
        waiting.push(slice);
        return true;
    }
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = file.ast.kind(slice) else {
        return false;
    };
    let elements = file.ast.list(*elts);
    if name.is("typing.Union") {
        waiting.extend_from_slice(elements);
        return true;
    }
    let is_annotated = name.is("typing.Annotated") || name.is("typing_extensions.Annotated");
    let first = elements.first().filter(|_| is_annotated);
    waiting.extend(first);
    first.is_some()
}

pub(super) fn is_immutable_newtype_call(
    file: &FileContext<'_>,
    (func, when): (Place, When),
) -> bool {
    newtype_original(file, func)
        .is_some_and(|original| is_immutable_annotation(file, original, when))
}

fn newtype_original(file: &FileContext<'_>, func: Place) -> Option<NodeId> {
    let value = only_assigned_value(file, func)?;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = file.ast.kind(value)
    else {
        return None;
    };
    let is_newtype = typing_places::is_typing(file, Place::file(*func), "NewType");
    let (args, keywords) = (file.ast.list(*args), file.ast.list(*keywords));
    if !is_newtype || args.len() + keywords.len() != 2 {
        return None;
    }
    let by_name = keywords.iter().find_map(|keyword| {
        let NodeKind::Keyword(keyword) = file.ast.kind(*keyword) else {
            return None;
        };
        let arg = keyword.arg?;
        (file.ast.identifier(arg) == "tp").then_some(keyword.value)
    });
    by_name.or_else(|| args.get(1).copied())
}

fn only_assigned_value(file: &FileContext<'_>, name: Place) -> Option<NodeId> {
    let binding = file.semantic.binding(reached_binding::only(file, name)?);
    if binding.kind != BindingKind::Assignment || binding.place.quoted.is_some() {
        return None;
    }
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    let NodeKind::Stmt(Stmt::Assign { value, .. }) = file.ast.kind(statement) else {
        return None;
    };
    Some(*value)
}

fn without_subscript(file: &FileContext<'_>, place: Place) -> Place {
    let tree = file.semantic.tree(file.ast, place);
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = tree.kind(place.node) {
        return Place {
            node: *value,
            ..place
        };
    }
    place
}

fn is_one_of(name: &QualifiedName, paths: &[&str]) -> bool {
    paths.iter().any(|path| name.is(path))
}
