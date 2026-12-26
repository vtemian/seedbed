use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, NodeList, TextRange};

use crate::binding::BindingKind;
use crate::definition;
use crate::flow::Split;
use crate::reference::ReferenceKind;
use crate::scope::ScopeKind;
use crate::walk::{Context, Definition, Special, Texts, Walker};

pub(crate) fn enter(walker: &mut Walker<'_>, node: NodeId, expression: &Expr, context: Context) {
    match expression {
        Expr::Name { id, ctx } => name(walker, node, (*id, *ctx), context),
        Expr::NamedExpr { target, value } => {
            walker.visit(*value, context);
            let target_context = around_comprehensions(walker, context);
            walker.locate(*target, context.scope);
            if let Some((name, _)) = walker.is_name(*target) {
                walker.bind(*target, BindingKind::NamedExpression, name, target_context);
            }
        }
        Expr::Lambda { args, body } => definition::lambda(walker, node, (*args, *body), context),
        Expr::ListComp { elt, generators } | Expr::SetComp { elt, generators } => {
            comprehension(walker, node, &[*elt], *generators, context);
        }
        Expr::GeneratorExp { elt, generators } => {
            comprehension(walker, node, &[*elt], *generators, context);
        }
        Expr::DictComp {
            key,
            value,
            generators,
        } => comprehension(walker, node, &[*key, *value], *generators, context),
        Expr::BoolOp { .. } => after(walker, node, 1, context),
        Expr::Compare { .. } => after(walker, node, 2, context),
        Expr::IfExp { test, body, orelse } => {
            walker.visit(*test, context);
            walker.visit(*body, context.conditional());
            walker.visit(*orelse, context.conditional());
        }
        Expr::Tuple { .. } | Expr::List { .. } | Expr::Starred { .. } => {
            let unpacked = Context {
                unpacked: true,
                ..context
            };
            walker.children(node, unpacked);
        }
        Expr::Subscript { value, slice, .. } => subscript(walker, (*value, *slice), context),
        Expr::Constant { .. } => {
            if context.names_types && context.texts == Texts::Plain && walker.is_text(node) {
                walker.quote(node, context);
            }
        }
        Expr::Call { func, .. } => call(walker, node, *func, context),
        Expr::FormattedValue { .. }
        | Expr::Interpolation { .. }
        | Expr::JoinedStr { .. }
        | Expr::TemplateStr { .. } => walker.children(node, context.names_types(false)),
        Expr::BinOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::Dict { .. }
        | Expr::Set { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Attribute { .. }
        | Expr::Slice { .. } => walker.children(node, context),
    }
}

fn name(
    walker: &mut Walker<'_>,
    node: NodeId,
    (name, ctx): (TextRange, ExprContext),
    context: Context,
) {
    let kind = match ctx {
        ExprContext::Load => {
            walker.refer(node, name, ReferenceKind::Load, context);
            return;
        }
        ExprContext::Store => context.target,
        ExprContext::Del => {
            walker.refer(node, name, ReferenceKind::Delete, context);
            BindingKind::Deletion
        }
    };
    walker.define(Definition { kind, name, node }, context);
}

fn after(walker: &mut Walker<'_>, node: NodeId, certain: usize, context: Context) {
    let ast = walker.ast;
    let mut operand = context;
    for (at, child) in ast.children(node).enumerate() {
        if at >= certain {
            operand = walker.split(operand, Split::Conditional).unconditional();
        }
        walker.visit(child, operand);
    }
}

fn around_comprehensions(walker: &mut Walker<'_>, context: Context) -> Context {
    let mut context = context.binds(BindingKind::NamedExpression);
    while let scope = &walker.draft.scopes[context.scope.at()]
        && scope.kind.is_comprehension()
        && let Some(parent) = scope.parent
    {
        context = Context {
            scope: parent,
            branch: scope.branch,
            conditional: true,
            ..context
        };
    }
    if context.conditional {
        return walker.split(context, Split::Conditional);
    }
    context
}

fn comprehension(
    walker: &mut Walker<'_>,
    node: NodeId,
    elements: &[NodeId],
    generators: NodeList,
    context: Context,
) {
    let ast = walker.ast;
    let kind = if matches!(ast.kind(node), NodeKind::Expr(Expr::GeneratorExp { .. })) {
        ScopeKind::Generator
    } else {
        ScopeKind::Comprehension
    };
    let inner = walker.open(kind, node, context);
    for (at, generator) in walker.list(generators).iter().enumerate() {
        let NodeKind::Comprehension(clause) = ast.kind(*generator) else {
            continue;
        };
        walker.locate(*generator, inner.scope);
        walker.visit(clause.iter, if at == 0 { context } else { inner });
        walker.visit(clause.target, inner.binds(BindingKind::Comprehension));
        walker.visit_all(clause.ifs, inner);
    }
    for element in elements {
        walker.visit(*element, inner);
    }
}

fn call(walker: &mut Walker<'_>, node: NodeId, function: NodeId, context: Context) {
    for child in walker.ast.children(node) {
        let is_function = child.0 == function.0;
        walker.visit(
            child,
            context.names_types(is_function && context.names_types),
        );
    }
}

fn subscript(walker: &mut Walker<'_>, (value, slice): (NodeId, NodeId), context: Context) {
    walker.visit(value, context);
    let special = if context.names_types && walker.reading(slice).is_none() {
        walker.special(value)
    } else {
        None
    };
    match special {
        None => walker.visit(slice, context),
        Some(Special::Literal) => walker.visit(slice, context.literal()),
        Some(Special::Annotated) => annotated(walker, slice, context),
    }
}

fn annotated(walker: &mut Walker<'_>, slice: NodeId, context: Context) {
    let ast = walker.ast;
    if !matches!(ast.kind(slice), NodeKind::Expr(Expr::Tuple { .. })) {
        walker.visit(slice, context);
        return;
    }
    walker.locate(slice, context.scope);
    for (at, child) in ast.children(slice).enumerate() {
        walker.visit(child, context.names_types(at == 0));
    }
}
