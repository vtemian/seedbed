use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{binding_facts, comparable, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const REDEFINED_LOOP_NAME: Rule = Rule {
    name: "redefined-loop-name",
    summary: "a for or with target overwritten in its body",
    advice: "use another name inside the body",
    origin: Origin::Ruff("PLW2901"),
    exempt_roles: &[],
    check: Check::File(check),
};

const TYPING_CASTS: &[&str] = &["typing.cast", "typing_extensions.cast", "_typeshed.cast"];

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
    "weakref.WeakValueDictionary",
    "weakref.WeakSet",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    For,
    With,
    Assignment,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Kind::For => "`for` loop",
            Kind::With => "`with` statement",
            Kind::Assignment => "assignment",
        }
    }
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [
        NodeType::For,
        NodeType::AsyncFor,
        NodeType::With,
        NodeType::AsyncWith,
    ];
    for statement in file.ast.of_kinds(&kinds) {
        check_statement(file, statement, found);
    }
}

fn check_statement(file: &FileContext<'_>, statement: NodeId, found: &mut Diagnostics) {
    let mut outer = Vec::new();
    let Some((kind, body)) = outer_targets(file.ast, statement, &mut outer) else {
        return;
    };
    if outer.is_empty() {
        return;
    }
    for (inner, target) in inner_targets(file, body) {
        for written in &outer {
            if comparable::same(file.ast, *written, target) {
                let message = message(file.ast, *written, kind, inner);
                found.push(file, target, message);
            }
        }
    }
}

fn message(ast: &Ast, written: NodeId, outer: Kind, inner: Kind) -> String {
    let text = ast.text(ast.range(written));
    let name = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let (outer_word, inner_word) = (outer.word(), inner.word());
    if outer == inner {
        return format!(
            "outer {outer_word} variable `{name}` overwritten by inner {inner_word} target"
        );
    }
    format!("{outer_word} variable `{name}` overwritten by {inner_word} target")
}

fn outer_targets<'ast>(
    ast: &'ast Ast,
    statement: NodeId,
    targets: &mut Vec<NodeId>,
) -> Option<(Kind, &'ast [NodeId])> {
    let NodeKind::Stmt(statement) = ast.kind(statement) else {
        return None;
    };
    if let Stmt::For { target, body, .. } | Stmt::AsyncFor { target, body, .. } = statement {
        add_targets(ast, *target, targets);
        return Some((Kind::For, ast.list(*body)));
    }
    let (Stmt::With { items, body, .. } | Stmt::AsyncWith { items, body, .. }) = statement else {
        return None;
    };
    add_item_targets(ast, ast.list(*items), targets);
    Some((Kind::With, ast.list(*body)))
}

fn add_item_targets(ast: &Ast, items: &[NodeId], targets: &mut Vec<NodeId>) {
    for item in items {
        if let NodeKind::WithItem(item) = ast.kind(*item)
            && let Some(written) = item.optional_vars
        {
            add_targets(ast, written, targets);
        }
    }
}

fn add_targets(ast: &Ast, target: NodeId, targets: &mut Vec<NodeId>) {
    let mut waiting = vec![target];
    while let Some(node) = waiting.pop() {
        let NodeKind::Expr(expression) = ast.kind(node) else {
            continue;
        };
        if let Expr::Starred { value, .. } = expression {
            targets.push(*value);
        } else if let Expr::Tuple { elts, .. } | Expr::List { elts, .. } = expression {
            waiting.extend(ast.list(*elts).iter().rev());
        } else if is_written(ast, expression) {
            targets.push(node);
        }
    }
}

fn is_written(ast: &Ast, expression: &Expr) -> bool {
    if let Expr::Name { id, .. } = expression {
        return !binding_facts::is_dummy(&ast.identifier(*id));
    }
    matches!(expression, Expr::Attribute { .. } | Expr::Subscript { .. })
}

fn inner_targets(file: &FileContext<'_>, body: &[NodeId]) -> Vec<(Kind, NodeId)> {
    let mut found = Vec::new();
    let mut targets = Vec::new();
    let mut waiting = body.to_vec();
    while let Some(node) = waiting.pop() {
        let kind = written_by(file, node, &mut targets);
        found.extend(targets.drain(..).map(|target| (kind, target)));
        let is_definition = matches!(
            file.ast.kind(node),
            NodeKind::Stmt(
                Stmt::ClassDef { .. } | Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. }
            )
        );
        if !is_definition {
            waiting.extend(file.ast.children(node).filter(|child| {
                matches!(
                    file.ast.kind(*child),
                    NodeKind::Stmt(_) | NodeKind::ExceptHandler(_) | NodeKind::MatchCase(_)
                )
            }));
        }
    }
    found
}

fn written_by(file: &FileContext<'_>, node: NodeId, targets: &mut Vec<NodeId>) -> Kind {
    let ast = file.ast;
    let NodeKind::Stmt(statement) = ast.kind(node) else {
        return Kind::Assignment;
    };
    if let Stmt::For { target, .. } | Stmt::AsyncFor { target, .. } = statement {
        add_targets(ast, *target, targets);
        return Kind::For;
    }
    if let Stmt::With { items, .. } | Stmt::AsyncWith { items, .. } = statement {
        add_item_targets(ast, ast.list(*items), targets);
        return Kind::With;
    }
    if let Stmt::Assign {
        targets: written,
        value,
        ..
    } = statement
    {
        add_assigned(file, (ast.list(*written), *value), targets);
    } else if let Stmt::AugAssign {
        target, value, op, ..
    } = statement
    {
        if !updates_in_place(file, *op, *value) {
            add_targets(ast, *target, targets);
        }
    } else if let Stmt::AnnAssign {
        target,
        value: Some(_),
        ..
    } = statement
    {
        add_targets(ast, *target, targets);
    }
    Kind::Assignment
}

fn add_assigned(
    file: &FileContext<'_>,
    (written, value): (&[NodeId], NodeId),
    targets: &mut Vec<NodeId>,
) {
    if written
        .first()
        .is_some_and(|first| is_cast(file, value, *first))
    {
        return;
    }
    for target in written {
        add_targets(file.ast, *target, targets);
    }
}

fn is_cast(file: &FileContext<'_>, value: NodeId, target: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { func, args, .. }) = file.ast.kind(value) else {
        return false;
    };
    let [_, argument] = file.ast.list(*args) else {
        return false;
    };
    let (NodeKind::Expr(Expr::Name { id: target, .. }), NodeKind::Expr(Expr::Name { id, .. })) =
        (file.ast.kind(target), file.ast.kind(*argument))
    else {
        return false;
    };
    file.ast.identifier(*target) == file.ast.identifier(*id) && names(file, *func, TYPING_CASTS)
}

fn updates_in_place(file: &FileContext<'_>, op: Operator, value: NodeId) -> bool {
    let is_set_like = matches!(
        op,
        Operator::Add | Operator::Sub | Operator::BitOr | Operator::BitAnd | Operator::BitXor
    );
    is_set_like && is_mutable(file, value)
}

fn is_mutable(file: &FileContext<'_>, value: NodeId) -> bool {
    let NodeKind::Expr(expression) = file.ast.kind(value) else {
        return false;
    };
    let Expr::Call { func, .. } = expression else {
        return matches!(
            expression,
            Expr::List { .. }
                | Expr::Dict { .. }
                | Expr::Set { .. }
                | Expr::ListComp { .. }
                | Expr::DictComp { .. }
                | Expr::SetComp { .. }
        );
    };
    let mut func = *func;
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(func) {
        func = *value;
    }
    names(file, func, MUTABLE_CALLS)
}

fn names(file: &FileContext<'_>, node: NodeId, paths: &[&str]) -> bool {
    seen_name::qualified_name(file, Place::file(node))
        .is_some_and(|name| paths.iter().any(|path| name.is(path)))
}
