use std::cell::LazyCell;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Binding, BindingKind, Place, Target};

use crate::ruff::seen_name::{self, When};
use crate::run::FileContext;

const ENUMS: [&str; 7] = [
    "enum.Enum",
    "enum.Flag",
    "enum.IntEnum",
    "enum.IntFlag",
    "enum.StrEnum",
    "enum.ReprEnum",
    "enum.CheckEnum",
];

#[derive(Clone, Copy)]
pub(super) enum Kin {
    Unsettled,
    Enumeration,
    Copying,
    Structure,
    TypedDict,
    Metaclass,
    CalledBase,
    Visitor,
    Handler,
}

#[derive(Default)]
pub(super) struct Families([OnceLock<HashSet<u32>>; 9]);

impl Families {
    fn of(&self, kin: Kin) -> &OnceLock<HashSet<u32>> {
        let [
            unsettled,
            enumeration,
            copying,
            structure,
            typed_dict,
            metaclass,
            called,
            visitor,
            handler,
        ] = &self.0;
        match kin {
            Kin::Unsettled => unsettled,
            Kin::Enumeration => enumeration,
            Kin::Copying => copying,
            Kin::Structure => structure,
            Kin::TypedDict => typed_dict,
            Kin::Metaclass => metaclass,
            Kin::CalledBase => called,
            Kin::Visitor => visitor,
            Kin::Handler => handler,
        }
    }
}

pub(super) fn is_enumeration(file: &FileContext<'_>, class: NodeId, when: When) -> bool {
    any_named_base(file, (class, when, Kin::Enumeration), &ENUMS)
}

pub(super) fn any_named_base(
    file: &FileContext<'_>,
    search: (NodeId, When, Kin),
    paths: &[&str],
) -> bool {
    any_base(file, search, |base, when| {
        let base = Place::file(subscripted(file.ast, base));
        seen_name::qualified_name_when(file, base, when)
            .is_some_and(|name| paths.iter().any(|path| name.is(path)))
    })
}

pub(super) fn any_base(
    file: &FileContext<'_>,
    (class, when, kin): (NodeId, When, Kin),
    holds: impl Fn(NodeId, When) -> bool,
) -> bool {
    let table = match when {
        When::Read => Some(When::Read),
        When::End => Some(When::End),
        When::Before(_) => None,
        When::After(_) => is_settled(file, class).then_some(When::End),
    };
    match table {
        Some(when) => family(file, (kin, when), |class| {
            bases(file, class).iter().any(|base| holds(*base, when))
        })
        .contains(&class.0),
        None => first_base(file, (class, when), |base| holds(base, when)),
    }
}

fn family<'found>(
    file: &'found FileContext<'_>,
    (kin, when): (Kin, When),
    starts: impl Fn(NodeId) -> bool,
) -> &'found HashSet<u32> {
    file.shared.families.of(kin).get_or_init(|| {
        let mut heirs = heirs(file, when);
        let classes = file.ast.of_kind(NodeType::ClassDef);
        let mut waiting: Vec<NodeId> = classes.filter(|class| starts(*class)).collect();
        let mut found = HashSet::new();
        while let Some(class) = waiting.pop() {
            if found.insert(class.0) {
                waiting.extend(heirs.remove(&class.0).into_iter().flatten());
            }
        }
        found
    })
}

fn heirs(file: &FileContext<'_>, when: When) -> HashMap<u32, Vec<NodeId>> {
    let mut heirs: HashMap<u32, Vec<NodeId>> = HashMap::new();
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let parents = bases(file, class).iter();
        for parent in parents.filter_map(|base| local_class(file, *base, when)) {
            heirs.entry(parent.0).or_default().push(class);
        }
    }
    heirs
}

fn is_settled(file: &FileContext<'_>, class: NodeId) -> bool {
    let bound = LazyCell::new(|| bound_once(file));
    let unsettled = family(file, (Kin::Unsettled, When::End), |class| {
        !has_settled_bases(file, class, &bound)
    });
    !unsettled.contains(&class.0)
}

fn bound_once<'file>(file: &FileContext<'file>) -> HashMap<&'file str, Option<usize>> {
    let (ast, semantic) = (file.ast, file.semantic);
    let mut bound = HashMap::new();
    for (_, binding) in semantic.bindings() {
        let is_at_top = binding.place.quoted.is_none()
            && binding.scope == semantic.module_scope()
            && binding.written_in == semantic.module_scope();
        let statement = ast
            .enclosing_statement(binding.place.node)
            .filter(|_| is_at_top);
        let end = statement.map(|statement| ast.range(statement).end);
        bound
            .entry(semantic.name(binding.name))
            .and_modify(|end| *end = None)
            .or_insert(end);
    }
    bound
}

fn has_settled_bases(
    file: &FileContext<'_>,
    class: NodeId,
    bound: &HashMap<&str, Option<usize>>,
) -> bool {
    let ast = file.ast;
    let start = ast.range(class).start;
    let is_at_top = ast
        .parent(class)
        .is_some_and(|parent| parent.0 == ast.root().0);
    is_at_top
        && bases(file, class).iter().all(|base| {
            let mut head = subscripted(ast, *base);
            while let NodeKind::Expr(Expr::Attribute { value, .. }) = ast.kind(head) {
                head = *value;
            }
            let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head) else {
                return true;
            };
            bound
                .get(ast.identifier(*id).as_ref())
                .is_none_or(|end| end.is_some_and(|end| end <= start))
        })
}

pub(super) fn first_base(
    file: &FileContext<'_>,
    (class, when): (NodeId, When),
    mut holds: impl FnMut(NodeId) -> bool,
) -> bool {
    let mut waiting: Vec<NodeId> = bases(file, class).iter().rev().copied().collect();
    let mut seen = HashSet::new();
    while let Some(base) = waiting.pop() {
        if holds(base) {
            return true;
        }
        if let Some(class) = local_class(file, base, when)
            && seen.insert(class.0)
        {
            waiting.extend(bases(file, class).iter().rev());
        }
    }
    false
}

fn bases<'file>(file: &FileContext<'file>, class: NodeId) -> &'file [NodeId] {
    if let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = file.ast.kind(class) {
        return file.ast.list(*bases);
    }
    &[]
}

pub(super) fn subscripted(ast: &Ast, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(node) {
        return *value;
    }
    node
}

pub(super) fn local_class(file: &FileContext<'_>, base: NodeId, when: When) -> Option<NodeId> {
    let base = Place::file(subscripted(file.ast, base));
    class_of(attribute(file, base, when)?)
}

pub(super) fn attribute<'file>(
    file: &FileContext<'file>,
    node: Place,
    when: When,
) -> Option<&'file Binding> {
    attribute_from(file, node, |head, name| {
        seen_name::target_when(file, (head, when), name)
    })
}

pub(super) fn attribute_from<'file>(
    file: &FileContext<'file>,
    node: Place,
    lookup: impl FnOnce(Place, &str) -> Target,
) -> Option<&'file Binding> {
    let ast = file.semantic.tree(file.ast, node);
    let mut attributes = Vec::new();
    let mut head = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head.node) {
        attributes.push(*attr);
        head.node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head.node) else {
        return None;
    };
    let Target::Binding(id) = lookup(head, &ast.identifier(*id)) else {
        return None;
    };
    let mut binding = file.semantic.binding(id);
    for attribute in attributes.into_iter().rev() {
        binding = member(file, class_of(binding)?, &ast.identifier(attribute))?;
    }
    Some(binding)
}

pub(super) fn member<'file>(
    file: &FileContext<'file>,
    class: NodeId,
    name: &str,
) -> Option<&'file Binding> {
    let semantic = file.semantic;
    let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
        return None;
    };
    let first = file.ast.list(*body).first()?;
    let symbol = semantic.symbol_named(semantic.scope_of(Place::file(*first))?, name)?;
    let bindings = semantic.symbol(symbol).bindings.iter();
    let mut found = bindings.map(|id| semantic.binding(*id));
    found
        .clone()
        .rfind(|binding| binding.kind != BindingKind::Declaration)
        .or_else(|| found.next_back())
}

pub(super) fn class_of(binding: &Binding) -> Option<NodeId> {
    let is_class = binding.kind == BindingKind::Class && binding.place.quoted.is_none();
    is_class.then_some(binding.place.node)
}
