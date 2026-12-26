use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt, TextRange};
use seedbed_python_semantic::{
    BindingKind, Import, Place, QualifiedName, Resolution, Root, ScopeKind, SymbolId, is_builtin,
};

use crate::ruff::comprehensions::shared;
use crate::ruff::star_builtins;
use crate::run::FileContext;

const MUTABLE_CALLS: &[&str] = &[
    "builtins.dict",
    "builtins.list",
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
    "builtins.bool",
    "builtins.bytes",
    "builtins.complex",
    "builtins.float",
    "builtins.frozendict",
    "builtins.frozenset",
    "builtins.int",
    "builtins.range",
    "builtins.slice",
    "builtins.str",
    "builtins.tuple",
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
    "builtins.bool",
    "builtins.bytes",
    "builtins.complex",
    "builtins.float",
    "builtins.int",
    "builtins.object",
    "builtins.range",
    "builtins.str",
    "collections.abc.Sized",
    "typing.LiteralString",
    "typing.Sized",
];

const IMMUTABLE_GENERICS: &[&str] = &[
    "builtins.frozendict",
    "builtins.frozenset",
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Seen {
    AtDefinition,
    FromBody,
}

pub(super) fn is_mutable_value(file: &FileContext<'_>, node: NodeId) -> bool {
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::Call { func, .. }) = kind {
        let func = without_subscript(file, *func);
        return is_mutable_callee(file, func, Seen::AtDefinition);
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

pub(super) fn is_mutable_callee(file: &FileContext<'_>, func: NodeId, seen: Seen) -> bool {
    named_at_visit(file, func, seen).is_some_and(|name| is_one_of(&name, MUTABLE_CALLS))
}

pub(super) fn is_immutable_callee(file: &FileContext<'_>, func: NodeId, seen: Seen) -> bool {
    named_at_visit(file, without_subscript(file, func), seen)
        .is_some_and(|name| is_one_of(&name, IMMUTABLE_CALLS))
}

pub(super) fn is_allowed_default(name: &QualifiedName) -> bool {
    is_one_of(name, MUTABLE_CALLS) || is_one_of(name, IMMUTABLE_CALLS)
}

pub(super) fn is_immutable_annotation(
    file: &FileContext<'_>,
    annotation: NodeId,
    seen: Seen,
) -> bool {
    let mut waiting = vec![annotation];
    while let Some(node) = waiting.pop() {
        if !is_immutable_part(file, (node, seen), &mut waiting) {
            return false;
        }
    }
    true
}

fn is_immutable_part(
    file: &FileContext<'_>,
    (node, seen): (NodeId, Seen),
    waiting: &mut Vec<NodeId>,
) -> bool {
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. }) = kind {
        return named_in_annotation(file, node, seen).is_some_and(|name| {
            is_one_of(&name, IMMUTABLE_TYPES) || is_one_of(&name, IMMUTABLE_GENERICS)
        });
    }
    if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
        return named_in_annotation(file, *value, seen)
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

pub(super) fn is_immutable_newtype_call(file: &FileContext<'_>, func: NodeId, seen: Seen) -> bool {
    let Some(original) = newtype_original(file, func, seen) else {
        return false;
    };
    is_immutable_annotation(file, original, seen)
}

fn newtype_original(file: &FileContext<'_>, func: NodeId, seen: Seen) -> Option<NodeId> {
    let value = only_assigned_value(file, func)?;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = file.ast.kind(value)
    else {
        return None;
    };
    let name = named(file, *func, seen)?;
    let is_newtype = name.is("typing.NewType") || name.is("typing_extensions.NewType");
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

fn only_assigned_value(file: &FileContext<'_>, name: NodeId) -> Option<NodeId> {
    let semantic = file.semantic;
    if !matches!(file.ast.kind(name), NodeKind::Expr(Expr::Name { .. })) {
        return None;
    }
    let reference = semantic.reference_at(Place::file(name))?;
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return None;
    };
    let [binding] = semantic.symbol(symbol).bindings.as_slice() else {
        return None;
    };
    let binding = semantic.binding(*binding);
    if binding.kind != BindingKind::Assignment || binding.place.quoted.is_some() {
        return None;
    }
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    let NodeKind::Stmt(Stmt::Assign { value, .. }) = file.ast.kind(statement) else {
        return None;
    };
    Some(*value)
}

fn without_subscript(file: &FileContext<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(node) {
        return *value;
    }
    node
}

fn named_in_annotation(file: &FileContext<'_>, node: NodeId, seen: Seen) -> Option<QualifiedName> {
    if seen == Seen::FromBody && file.semantic.defers_annotations() {
        return named(file, node, seen);
    }
    let definition = file.ast.enclosing_statement(node)?;
    builtin_seen_from(file, node, definition).or_else(|| named(file, node, seen))
}

fn named_at_visit(file: &FileContext<'_>, node: NodeId, seen: Seen) -> Option<QualifiedName> {
    let (root, _) = split_attributes(file, node);
    builtin_seen_from(file, node, root).or_else(|| named(file, node, seen))
}

fn builtin_seen_from(file: &FileContext<'_>, node: NodeId, from: NodeId) -> Option<QualifiedName> {
    let (root, attributes) = split_attributes(file, node);
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(root) else {
        return None;
    };
    let written = file.ast.identifier(*id);
    if !is_builtin(&written) || !shared::is_visible_at(file, Place::file(from), &written) {
        return None;
    }
    Some(with_attributes(file, builtin(&written), attributes))
}

fn builtin(written: &str) -> QualifiedName {
    QualifiedName {
        root: Root::Absolute,
        path: format!("builtins.{written}"),
    }
}

fn with_attributes(
    file: &FileContext<'_>,
    mut name: QualifiedName,
    attributes: Vec<TextRange>,
) -> QualifiedName {
    for attribute in attributes.into_iter().rev() {
        name.path.push('.');
        name.path.push_str(&file.ast.identifier(attribute));
    }
    name
}

fn named(file: &FileContext<'_>, node: NodeId, seen: Seen) -> Option<QualifiedName> {
    match seen {
        Seen::AtDefinition => named_at_definition(file, node),
        Seen::FromBody => named_from_body(file, node),
    }
}

fn named_at_definition(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    let name = star_builtins::qualified_name(file, node)?;
    let (root, _) = split_attributes(file, node);
    let is_bound_later = symbol_of(file, root).is_some_and(|symbol| {
        let start = file.ast.range(node).start;
        let bindings = &file.semantic.symbol(symbol).bindings;
        bindings
            .first()
            .is_some_and(|first| file.semantic.binding(*first).range.start > start)
    });
    (!is_bound_later).then_some(name)
}

fn named_from_body(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    let (root, attributes) = split_attributes(file, node);
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(root) else {
        return None;
    };
    let written = file.ast.identifier(*id);
    let name = match visible_symbol(file, root, &written) {
        Some(symbol) => imported(file, symbol)?,
        None if is_builtin(&written) => builtin(&written),
        None => return None,
    };
    Some(with_attributes(file, name, attributes))
}

fn split_attributes(file: &FileContext<'_>, node: NodeId) -> (NodeId, Vec<TextRange>) {
    let mut attributes = Vec::new();
    let mut root = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(root) {
        attributes.push(*attr);
        root = *value;
    }
    (root, attributes)
}

fn symbol_of(file: &FileContext<'_>, name: NodeId) -> Option<SymbolId> {
    let reference = file.semantic.reference_at(Place::file(name))?;
    let Resolution::Symbol(symbol) = file.semantic.reference(reference).resolution else {
        return None;
    };
    Some(symbol)
}

fn visible_symbol(file: &FileContext<'_>, node: NodeId, name: &str) -> Option<SymbolId> {
    let semantic = file.semantic;
    let own = semantic.scope_of(Place::file(node));
    let start = file.ast.range(node).start;
    let is_bound_before = |symbol: SymbolId| {
        let first = semantic.symbol(symbol).bindings.first();
        first.is_some_and(|first| semantic.binding(*first).range.start < start)
    };
    let mut next = own;
    while let Some(id) = next {
        let scope = semantic.scope(id);
        if let Some(symbol) = semantic.symbol_named(id, name)
            && (scope.kind != ScopeKind::Class || (own == Some(id) && is_bound_before(symbol)))
        {
            return Some(symbol);
        }
        next = scope.parent;
    }
    None
}

fn imported(file: &FileContext<'_>, symbol: SymbolId) -> Option<QualifiedName> {
    let last = file.semantic.symbol(symbol).bindings.last()?;
    let BindingKind::Import(import) = file.semantic.binding(*last).kind else {
        return None;
    };
    let path = match file.semantic.import(import) {
        Import::Module {
            path,
            renamed: true,
        } => path.clone(),
        Import::Module {
            path,
            renamed: false,
        } => path.split('.').next().unwrap_or_default().to_owned(),
        Import::Member {
            level: 0,
            module: Some(module),
            name,
        } => format!("{module}.{name}"),
        Import::Member { .. } => return None,
    };
    Some(QualifiedName {
        root: Root::Absolute,
        path,
    })
}

fn is_one_of(name: &QualifiedName, paths: &[&str]) -> bool {
    paths.iter().any(|path| name.is(path))
}

pub(super) fn is_mutable_path(name: &QualifiedName) -> bool {
    is_one_of(name, MUTABLE_CALLS)
}
