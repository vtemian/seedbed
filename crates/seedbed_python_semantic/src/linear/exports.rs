use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};

use super::nodes::{Kind, Slot};
use super::visit::Visitor;
use super::{Exported, Target};
use crate::binding::{Binding, BindingKind};
use crate::id::BindingId;
use crate::scope::Place;
use crate::{Root, Semantic};

const NAME: &str = "__all__";

pub(super) fn exported(builder: &mut Visitor<'_>, ast: &Ast, targets: &[Target]) -> Vec<Exported> {
    let model = builder.model;
    let Some(name) = model.names.find(NAME) else {
        return Vec::new();
    };
    let module = model.module_scope();
    let values: Vec<NodeId> = model
        .bindings
        .iter()
        .filter(|binding| binding.written_in == module && binding.name == name)
        .filter_map(|binding| assigned(ast, binding))
        .collect();
    let reader = Reader {
        ast,
        model,
        targets,
    };
    let mut exported = Vec::new();
    for node in values.into_iter().flat_map(|value| reader.elements(value)) {
        let Some(Constant::Text(text)) = ast.constant(node) else {
            continue;
        };
        let text = text.into_owned();
        let target = target(builder, &text, ast.range(node).start);
        exported.push(Exported {
            name: text,
            range: ast.range(node),
            node,
            target,
        });
    }
    exported
}

fn target(builder: &mut Visitor<'_>, text: &str, start: usize) -> Target {
    let model = builder.model;
    let module = model.module_scope();
    let found = model
        .names
        .find(text)
        .and_then(|name| builder.nodes.current((Slot::Own(module), name)));
    let Some(found) = found else {
        return if super::is_known(text, builder.dialect.minor) {
            Target::Builtin
        } else if model.stars.iter().any(|star| star.scope == module) {
            Target::Starred
        } else {
            Target::Undefined
        };
    };
    builder.nodes.mark(found, start);
    let node = builder.nodes.node(found);
    match (node.kind, node.binding) {
        (Kind::Builtin, _) => Target::Builtin,
        (Kind::Value | Kind::Annotation, Some(binding)) => Target::Binding(binding),
        (
            Kind::Value
            | Kind::Annotation
            | Kind::Deletion { .. }
            | Kind::HandlerEnd { .. }
            | Kind::Declared { .. }
            | Kind::Synthetic,
            _,
        ) => Target::Implicit,
    }
}

fn assigned(ast: &Ast, binding: &Binding) -> Option<NodeId> {
    if binding.place.quoted.is_some() {
        return None;
    }
    let target = binding.place.node;
    let NodeKind::Stmt(statement) = ast.kind(ast.parent(target)?) else {
        return None;
    };
    if let Stmt::Assign { targets, value, .. } = statement {
        return (ast.list(*targets).first()?.0 == target.0).then_some(*value);
    }
    if let Stmt::AnnAssign { value, .. } = statement {
        return *value;
    }
    if let Stmt::AugAssign { value, .. } = statement {
        return Some(*value);
    }
    None
}

struct Reader<'read> {
    ast: &'read Ast,
    model: &'read Semantic,
    targets: &'read [Target],
}

impl Reader<'_> {
    fn elements(&self, value: NodeId) -> Vec<NodeId> {
        let mut found = Vec::new();
        let mut part = value;
        while let NodeKind::Expr(Expr::BinOp { left, right, .. }) = self.ast.kind(part) {
            self.sequence(*right, &mut found);
            part = *left;
        }
        self.sequence(part, &mut found);
        found
    }

    fn sequence(&self, value: NodeId, found: &mut Vec<NodeId>) {
        let ast = self.ast;
        let mut value = value;
        while let NodeKind::Expr(Expr::NamedExpr { value: inner, .. }) = ast.kind(value) {
            value = *inner;
        }
        if matches!(
            ast.kind(value),
            NodeKind::Expr(Expr::List { .. } | Expr::Tuple { .. })
        ) {
            found.extend(ast.children(value));
        } else if let Some(argument) = self.converted(value) {
            found.extend(ast.children(argument));
        }
    }

    fn converted(&self, call: NodeId) -> Option<NodeId> {
        let ast = self.ast;
        let NodeKind::Expr(Expr::Call {
            func,
            args,
            keywords,
        }) = ast.kind(call)
        else {
            return None;
        };
        let mut func = *func;
        if let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(func) {
            func = *value;
        }
        let takes_one = args.len == 1 && keywords.len == 0 && self.is_converter(func);
        let argument = *ast.list(*args).first().filter(|_| takes_one)?;
        matches!(
            ast.kind(argument),
            NodeKind::Expr(Expr::List { .. } | Expr::Set { .. } | Expr::Tuple { .. })
        )
        .then_some(argument)
    }

    fn is_converter(&self, func: NodeId) -> bool {
        self.path(func).is_some_and(|path| {
            matches!(
                &*path,
                ".list" | ".tuple" | "builtins.list" | "builtins.tuple"
            )
        })
    }

    fn path(&self, func: NodeId) -> Option<String> {
        let (mut head, mut member) = (func, None);
        if let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = self.ast.kind(func) {
            (head, member) = (*value, Some(*attr));
        }
        let NodeKind::Expr(Expr::Name { id, .. }) = self.ast.kind(head) else {
            return None;
        };
        let reference = self.model.reference_at(Place::file(head))?;
        let mut path = match self.targets[reference.at()] {
            Target::Builtin => format!(".{}", self.ast.identifier(*id)),
            Target::Binding(binding) => self.imported(binding)?,
            Target::Implicit | Target::Undefined | Target::Starred => return None,
        };
        if let Some(member) = member {
            path.push('.');
            path.push_str(&self.ast.identifier(member));
        }
        Some(path)
    }

    fn imported(&self, binding: BindingId) -> Option<String> {
        let BindingKind::Import(import) = self.model.binding(binding).kind else {
            return None;
        };
        let name = self.model.imported_name(import);
        (name.root == Root::Absolute).then_some(name.path)
    }
}
