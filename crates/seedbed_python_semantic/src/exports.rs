use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, NodeList, Operator, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant};

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::reference::{Reference, ReferenceKind};

const NAME: &str = "__all__";
const HARMLESS: &[&str] = &[
    "__add__",
    "__contains__",
    "__getitem__",
    "__iter__",
    "__len__",
    "copy",
    "count",
    "index",
    "reverse",
    "sort",
];

pub struct Export {
    pub name: String,
    pub range: TextRange,
    pub node: NodeId,
}

pub struct Exports {
    pub names: Vec<Export>,
    pub complete: bool,
}

pub(crate) fn exports(model: &Semantic, ast: &Ast) -> Option<Exports> {
    let id = model.symbol_named(model.module_scope(), NAME)?;
    let symbol = model.symbol(id);
    let mut found = Exports {
        names: Vec::new(),
        complete: true,
    };
    let mut references = symbol.references.iter().peekable();
    for binding in &symbol.bindings {
        let binding = model.binding(*binding);
        while let Some(id) = references.next_if(|id| model.reference(**id).order < binding.order) {
            found.use_of(model, ast, model.reference(*id));
        }
        found.bound(model, ast, binding);
    }
    for id in references {
        found.use_of(model, ast, model.reference(*id));
    }
    Some(found)
}

impl Exports {
    fn bound(&mut self, model: &Semantic, ast: &Ast, binding: &Binding) {
        let value = if binding.is_remote() || binding.unpacked {
            None
        } else {
            assigned(ast, binding)
        };
        let Some(value) = value else {
            self.complete = false;
            return;
        };
        let replaces = binding.kind != BindingKind::AugmentedAssignment
            && model
                .flow
                .parent(model.flow.settled(binding.branch))
                .is_none()
            && !parts(ast, value).iter().any(|part| is_all(ast, *part));
        if replaces {
            self.names.clear();
            self.complete = true;
        }
        self.extend(ast, value, binding.kind != BindingKind::AugmentedAssignment);
    }

    fn use_of(&mut self, model: &Semantic, ast: &Ast, reference: &Reference) {
        if reference.kind != ReferenceKind::Load || reference.place.quoted.is_some() {
            return;
        }
        let Some(parent) = ast.parent(reference.place.node) else {
            return;
        };
        let NodeKind::Expr(expression) = ast.kind(parent) else {
            return;
        };
        if let Expr::Subscript {
            ctx: ExprContext::Store | ExprContext::Del,
            ..
        } = expression
        {
            self.complete = false;
        }
        let Expr::Attribute { attr, .. } = expression else {
            return;
        };
        let method = ast.identifier(*attr);
        if HARMLESS.contains(&method.as_ref()) {
            return;
        }
        let argument = only_argument(ast, parent);
        match (method.as_ref(), argument) {
            ("append", Some(value)) if reference.scope == model.module_scope() => {
                self.push(ast, value);
            }
            ("extend", Some(value)) if reference.scope == model.module_scope() => {
                self.extend(ast, value, false);
            }
            _ => self.complete = false,
        }
    }

    fn extend(&mut self, ast: &Ast, value: NodeId, allows_itself: bool) {
        for part in parts(ast, value) {
            if matches!(
                ast.kind(part),
                NodeKind::Expr(Expr::List { .. } | Expr::Tuple { .. })
            ) {
                ast.children(part).for_each(|name| self.push(ast, name));
            } else if !(allows_itself && is_all(ast, part)) {
                self.complete = false;
            }
        }
    }

    fn push(&mut self, ast: &Ast, node: NodeId) {
        let Some(Constant::Text(name)) = ast.constant(node) else {
            self.complete = false;
            return;
        };
        self.names.push(Export {
            name: name.into_owned(),
            range: ast.range(node),
            node,
        });
    }
}

fn assigned(ast: &Ast, binding: &Binding) -> Option<NodeId> {
    let statement = ast.parent(binding.place.node)?;
    let NodeKind::Stmt(statement) = ast.kind(statement) else {
        return None;
    };
    if let Stmt::Assign { value, .. }
    | Stmt::AnnAssign {
        value: Some(value), ..
    }
    | Stmt::AugAssign {
        op: Operator::Add,
        value,
        ..
    } = statement
    {
        return Some(*value);
    }
    None
}

fn parts(ast: &Ast, value: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::Add,
            right,
        }) = ast.kind(node)
        {
            waiting.extend([*right, *left]);
        } else {
            found.push(node);
        }
    }
    found
}

fn is_all(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == NAME)
}

fn only_argument(ast: &Ast, function: NodeId) -> Option<NodeId> {
    let NodeKind::Expr(Expr::Call {
        func,
        args: NodeList { len: 1, .. },
        keywords: NodeList { len: 0, .. },
    }) = ast.kind(ast.parent(function)?)
    else {
        return None;
    };
    if func.0 != function.0 {
        return None;
    }
    ast.children(ast.parent(function)?).nth(1)
}
