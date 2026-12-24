use std::collections::HashMap;

use seedbed_project::Role;
use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::{Ast, Constant};
use seedbed_python_semantic::{Binding, BindingKind, Place, QuotedId, SymbolId};

use crate::diagnostic::Diagnostics;
use crate::house::expressions::Names;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const TUPLES: [&str; 1] = ["builtins.tuple"];
const SEQUENCES: [&str; 4] = [
    "builtins.list",
    "typing.Sequence",
    "typing_extensions.Sequence",
    "collections.abc.Sequence",
];
const NESTED_TYPE: &str = "a tuple type is a type argument, or a list sits in a list or tuple; use a NamedTuple or dataclass";
const NESTED_SEQUENCE: &str = "a list, tuple, set or generator is built of lists or tuples; build NamedTuple or dataclass records";
const TUPLE_IN_DICT: &str = "a tuple is a dict key or value; use a NamedTuple or dataclass";
const POSITIONAL_READ: &str =
    "a nested sequence is read by position; use a NamedTuple or dataclass and read its field";

pub(crate) const NESTED_SEQUENCES: Rule = Rule {
    name: "nested-sequences",
    summary: "a record held by position in a list, tuple, set or dict",
    advice: "a record held by a list, tuple, set or dict is a NamedTuple or dataclass, read by field name",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Sequence,
    Tuple,
}

struct Types<'names, 'run> {
    names: &'names Names<'run>,
    aliases: HashMap<SymbolId, Kind>,
}

impl Types<'_, '_> {
    fn declared(&self, place: Place) -> Option<Kind> {
        if self.names.may_name(place, &TUPLES) {
            return Some(Kind::Tuple);
        }
        self.names
            .may_name(place, &SEQUENCES)
            .then_some(Kind::Sequence)
    }

    fn head(&self, place: Place) -> Option<Kind> {
        self.declared(place).or_else(|| self.alias(place))
    }

    fn alias(&self, place: Place) -> Option<Kind> {
        let symbol = self.names.symbol(place)?;
        self.aliases.get(&symbol).copied()
    }

    fn member(&self, place: Place) -> Option<Kind> {
        let tree = self.names.tree(place);
        if let NodeKind::Expr(Expr::Subscript { value, .. }) = tree.kind(place.node) {
            return self.head(Place {
                node: *value,
                ..place
            });
        }
        self.alias(place)
    }

    fn is_nested(&self, place: Place, value: NodeId, slice: NodeId) -> bool {
        let at = |node| Place { node, ..place };
        let members: Vec<Kind> = self
            .names
            .members(at(slice))
            .into_iter()
            .filter_map(|member| self.member(member))
            .collect();
        members.contains(&Kind::Tuple) || (!members.is_empty() && self.head(at(value)).is_some())
    }

    fn read_aliases(&mut self, file: &FileContext<'_>) {
        let mut dependents: HashMap<SymbolId, Vec<SymbolId>> = HashMap::new();
        let mut waiting = Vec::new();
        let bound = file.semantic.symbols().flat_map(|(symbol, entry)| {
            let bindings = entry.bindings.iter();
            bindings.map(move |binding| (symbol, *binding))
        });
        for (symbol, binding) in bound {
            let Some(value) = alias_value(file.ast, file.semantic.binding(binding)) else {
                continue;
            };
            let value = self.names.unquoted(Place::file(value));
            let (head, subscripted) = head_of(self.names.tree(value), value);
            if let Some(kind) = self.declared(head).filter(|_| subscripted) {
                waiting.push((symbol, kind));
            } else if let Some(other) = self.names.symbol(head) {
                dependents.entry(other).or_default().push(symbol);
            }
        }
        self.spread(waiting, &dependents);
    }

    fn spread(
        &mut self,
        mut waiting: Vec<(SymbolId, Kind)>,
        dependents: &HashMap<SymbolId, Vec<SymbolId>>,
    ) {
        while let Some((symbol, kind)) = waiting.pop() {
            if self
                .aliases
                .get(&symbol)
                .is_some_and(|known| *known >= kind)
            {
                continue;
            }
            self.aliases.insert(symbol, kind);
            let next = dependents.get(&symbol).into_iter().flatten();
            waiting.extend(next.map(|dependent| (*dependent, kind)));
        }
    }
}

fn alias_value(ast: &Ast, binding: &Binding) -> Option<NodeId> {
    let target = binding.place;
    let aliasing = matches!(
        binding.kind,
        BindingKind::Assignment | BindingKind::AnnotatedAssignment | BindingKind::TypeAlias
    );
    if target.quoted.is_some() || !aliasing {
        return None;
    }
    let NodeKind::Stmt(statement) = ast.kind(ast.parent(target.node)?) else {
        return None;
    };
    if let Stmt::Assign { value, .. } | Stmt::TypeAlias { value, .. } = statement {
        return Some(*value);
    }
    if let Stmt::AnnAssign { value, .. } = statement {
        return *value;
    }
    None
}

fn head_of(tree: &Ast, place: Place) -> (Place, bool) {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = tree.kind(place.node) {
        let head = Place {
            node: *value,
            ..place
        };
        return (head, true);
    }
    (place, false)
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let names = Names::new(file);
    let mut types = Types {
        names: &names,
        aliases: HashMap::new(),
    };
    types.read_aliases(file);
    check_tree(&types, None, file.ast, found);
    for (id, quoted) in file.semantic.quoted() {
        check_tree(&types, Some(id), quoted.annotation.ast(), found);
    }
}

fn check_tree(
    types: &Types<'_, '_>,
    quoted: Option<QuotedId>,
    tree: &Ast,
    found: &mut Diagnostics,
) {
    for node in tree.nodes() {
        let place = Place { quoted, node };
        let nested = matches!(
            tree.kind(node),
            NodeKind::Expr(Expr::Subscript { value, slice, .. })
                if types.is_nested(place, *value, *slice)
        );
        let faults = [
            nested.then_some(NESTED_TYPE),
            holds_sequences(tree, node).then_some(NESTED_SEQUENCE),
            holds_tuple_entry(tree, node).then_some(TUPLE_IN_DICT),
            is_positional_read(tree, node).then_some(POSITIONAL_READ),
        ];
        for message in faults.into_iter().flatten() {
            types.names.report(place, message.to_owned(), found);
        }
    }
}

fn holds_sequences(tree: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(expression) = tree.kind(node) else {
        return false;
    };
    if is_slice(tree, node) {
        return false;
    }
    match expression {
        Expr::ListComp { elt, .. } | Expr::SetComp { elt, .. } | Expr::GeneratorExp { elt, .. } => {
            is_sequence(tree, *elt)
        }
        Expr::List {
            elts,
            ctx: ExprContext::Load,
        }
        | Expr::Tuple {
            elts,
            ctx: ExprContext::Load,
        }
        | Expr::Set { elts } => tree
            .list(*elts)
            .iter()
            .any(|element| is_sequence(tree, *element)),
        Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::BoolOp { .. }
        | Expr::NamedExpr { .. }
        | Expr::BinOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::Lambda { .. }
        | Expr::IfExp { .. }
        | Expr::Dict { .. }
        | Expr::DictComp { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Compare { .. }
        | Expr::Call { .. }
        | Expr::FormattedValue { .. }
        | Expr::Interpolation { .. }
        | Expr::JoinedStr { .. }
        | Expr::TemplateStr { .. }
        | Expr::Constant { .. }
        | Expr::Attribute { .. }
        | Expr::Subscript { .. }
        | Expr::Starred { .. }
        | Expr::Name { .. }
        | Expr::Slice { .. } => false,
    }
}

fn is_slice(tree: &Ast, node: NodeId) -> bool {
    tree.parent(node).is_some_and(|parent| {
        matches!(
            tree.kind(parent),
            NodeKind::Expr(Expr::Subscript { slice, .. }) if slice.0 == node.0
        )
    })
}

fn is_sequence(tree: &Ast, node: NodeId) -> bool {
    matches!(
        tree.kind(node),
        NodeKind::Expr(Expr::List { .. } | Expr::Tuple { .. } | Expr::ListComp { .. })
    )
}

fn holds_tuple_entry(tree: &Ast, node: NodeId) -> bool {
    matches!(
        tree.kind(node),
        NodeKind::Expr(Expr::Dict { .. } | Expr::DictComp { .. })
    ) && tree
        .children(node)
        .any(|child| matches!(tree.kind(child), NodeKind::Expr(Expr::Tuple { .. })))
}

fn unsigned(tree: &Ast, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::Invert | UnaryOperator::Not | UnaryOperator::UAdd | UnaryOperator::USub,
        operand,
    }) = tree.kind(node)
    {
        return *operand;
    }
    node
}

fn is_positional_read(tree: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = tree.kind(node) else {
        return false;
    };
    let NodeKind::Expr(Expr::Subscript { slice: inner, .. }) = tree.kind(*value) else {
        return false;
    };
    let index = unsigned(tree, *slice);
    let keyed = matches!(tree.kind(*inner), NodeKind::Expr(Expr::Slice { .. }))
        || matches!(tree.constant(*inner), Some(Constant::Text(_)));
    matches!(
        tree.constant(index),
        Some(Constant::Integer(_) | Constant::Bool(_))
    ) && !keyed
}
