use seedbed_python::{Arguments, Expr, NodeId, NodeKind, NodeList, TextRange};

use crate::binding::BindingKind;
use crate::scope::ScopeKind;
use crate::walk::{Context, Walker};

pub(crate) struct Function {
    pub(crate) name: TextRange,
    pub(crate) args: NodeId,
    pub(crate) body: NodeList,
    pub(crate) decorators: NodeList,
    pub(crate) returns: Option<NodeId>,
    pub(crate) type_parameters: NodeList,
}

pub(crate) struct Class {
    pub(crate) name: TextRange,
    pub(crate) bases: NodeList,
    pub(crate) keywords: NodeList,
    pub(crate) body: NodeList,
    pub(crate) decorators: NodeList,
    pub(crate) type_parameters: NodeList,
}

pub(crate) fn function(
    walker: &mut Walker<'_>,
    node: NodeId,
    function: &Function,
    context: Context,
) {
    walker.visit_all(function.decorators, context);
    defaults(walker, function.args, context);
    let inner = type_parameters(walker, node, function.type_parameters, context);
    signature(walker, node, function, inner);
    let body = walker.open(ScopeKind::Function, node, inner);
    walker.bind(node, BindingKind::Function, function.name, context);
    parameters(walker, function.args, body);
    walker.visit_all(function.body, body);
}

pub(crate) fn lambda(
    walker: &mut Walker<'_>,
    node: NodeId,
    (args, body): (NodeId, NodeId),
    context: Context,
) {
    defaults(walker, args, context);
    let inner = walker.open(ScopeKind::Lambda, node, context);
    parameters(walker, args, inner);
    walker.visit(body, inner);
}

pub(crate) fn class(walker: &mut Walker<'_>, node: NodeId, class: &Class, context: Context) {
    walker.visit_all(class.decorators, context);
    let inner = type_parameters(walker, node, class.type_parameters, context);
    if inner.scope != context.scope {
        walker.keep_private(inner.scope, class.name, true);
    }
    for base in walker.list(class.bases) {
        let is_generic = matches!(
            walker.ast.kind(*base),
            NodeKind::Expr(Expr::Subscript { .. })
        );
        walker.visit(*base, inner.names_types(is_generic));
    }
    walker.visit_all(class.keywords, inner);
    let body = walker.open(ScopeKind::Class, node, inner);
    walker.keep_private(body.scope, class.name, false);
    walker.visit_all(class.body, body);
    walker.bind(node, BindingKind::Class, class.name, context);
}

pub(crate) fn type_parameters(
    walker: &mut Walker<'_>,
    node: NodeId,
    parameters: NodeList,
    context: Context,
) -> Context {
    if parameters.len == 0 {
        return context;
    }
    let inner = walker.open(ScopeKind::TypeParameters, node, context);
    walker.visit_all(parameters, inner);
    inner
}

pub(crate) fn annotation(walker: &mut Walker<'_>, node: NodeId, context: Context) -> Context {
    if walker.draft.deferred {
        return walker
            .open(ScopeKind::Annotation, node, context)
            .names_types(true);
    }
    context.names_types(true)
}

fn arguments<'walk>(walker: &Walker<'walk>, node: NodeId) -> Option<&'walk Arguments> {
    let ast = walker.ast;
    if let NodeKind::Arguments(arguments) = ast.kind(node) {
        return Some(arguments);
    }
    None
}

fn defaults(walker: &mut Walker<'_>, node: NodeId, context: Context) {
    let Some(arguments) = arguments(walker, node) else {
        return;
    };
    walker.visit_all(arguments.defaults, context);
    for default in walker.optional_list(arguments.kw_defaults).iter().flatten() {
        walker.visit(*default, context);
    }
}

fn every_parameter(walker: &Walker<'_>, node: NodeId) -> Vec<NodeId> {
    let Some(arguments) = arguments(walker, node) else {
        return Vec::new();
    };
    let mut found = walker.list(arguments.posonlyargs).to_vec();
    found.extend(walker.list(arguments.args));
    found.extend(arguments.vararg);
    found.extend(walker.list(arguments.kwonlyargs));
    found.extend(arguments.kwarg);
    found
}

fn signature(walker: &mut Walker<'_>, node: NodeId, function: &Function, context: Context) {
    let ast = walker.ast;
    let parameters = every_parameter(walker, function.args);
    let mut annotations: Vec<NodeId> = parameters
        .into_iter()
        .filter_map(|parameter| match ast.kind(parameter) {
            NodeKind::Arg(arg) => arg.annotation,
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => None,
        })
        .collect();
    annotations.extend(function.returns);
    if annotations.is_empty() {
        return;
    }
    let context = annotation(walker, node, context);
    for annotation in annotations {
        walker.visit(annotation, context);
    }
}

fn parameters(walker: &mut Walker<'_>, node: NodeId, context: Context) {
    let ast = walker.ast;
    walker.locate(node, context.scope);
    for parameter in every_parameter(walker, node) {
        if let NodeKind::Arg(arg) = ast.kind(parameter) {
            let context = context.binds(BindingKind::Parameter);
            walker.bind(parameter, BindingKind::Parameter, arg.arg, context);
        }
    }
}
