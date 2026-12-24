use seedbed_python::{
    ExceptHandler, IdentifierList, NodeId, NodeKind, NodeList, Pattern, Stmt, TextRange,
};

use crate::binding::{BindingKind, Declaration, DeclarationKind};
use crate::definition::{self, Class, Function};
use crate::flow::{Arm, Split};
use crate::import::{Import, StarImport};
use crate::reference::ReferenceKind;
use crate::scope::ScopeKind;
use crate::walk::{Context, Walker};

pub(crate) fn enter(walker: &mut Walker<'_>, node: NodeId, statement: &Stmt, context: Context) {
    match statement {
        Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. } => {
            define(walker, node, statement, context);
        }
        Stmt::Assign { .. }
        | Stmt::AugAssign { .. }
        | Stmt::AnnAssign { .. }
        | Stmt::TypeAlias { .. } => assign(walker, node, statement, context),
        Stmt::For { .. }
        | Stmt::AsyncFor { .. }
        | Stmt::While { .. }
        | Stmt::If { .. }
        | Stmt::With { .. }
        | Stmt::AsyncWith { .. }
        | Stmt::Match { .. }
        | Stmt::Try { .. }
        | Stmt::TryStar { .. } => branch(walker, statement, context),
        Stmt::Import { names } => import(walker, *names, context),
        Stmt::ImportFrom {
            module,
            names,
            level,
        } => import_from(
            walker,
            node,
            (*module, level.unwrap_or_default()),
            *names,
            context,
        ),
        Stmt::Global { names } => declare(walker, node, DeclarationKind::Global, *names, context),
        Stmt::Nonlocal { names } => {
            declare(walker, node, DeclarationKind::Nonlocal, *names, context);
        }
        Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::Raise { .. }
        | Stmt::Assert { .. }
        | Stmt::Expr { .. }
        | Stmt::Pass => walker.children(node, context),
        Stmt::Break | Stmt::Continue => walker.draft.flow.jump(context.branch),
    }
}

fn define(walker: &mut Walker<'_>, node: NodeId, statement: &Stmt, context: Context) {
    if let Stmt::FunctionDef {
        name,
        args,
        body,
        decorator_list,
        returns,
        type_params,
        ..
    }
    | Stmt::AsyncFunctionDef {
        name,
        args,
        body,
        decorator_list,
        returns,
        type_params,
        ..
    } = statement
    {
        let function = Function {
            name: *name,
            args: *args,
            body: *body,
            decorators: *decorator_list,
            returns: *returns,
            type_parameters: *type_params,
        };
        definition::function(walker, node, &function, context);
    }
    if let Stmt::ClassDef {
        name,
        bases,
        keywords,
        body,
        decorator_list,
        type_params,
    } = statement
    {
        let class = Class {
            name: *name,
            bases: *bases,
            keywords: *keywords,
            body: *body,
            decorators: *decorator_list,
            type_parameters: *type_params,
        };
        definition::class(walker, node, &class, context);
    }
}

fn assign(walker: &mut Walker<'_>, node: NodeId, statement: &Stmt, context: Context) {
    if let Stmt::Assign { targets, value, .. } = statement {
        walker.visit(*value, context);
        walker.visit_all(*targets, context.binds(BindingKind::Assignment));
    }
    if let Stmt::AugAssign { target, value, .. } = statement {
        if let Some((name, _)) = walker.is_name(*target) {
            walker.refer(*target, name, ReferenceKind::Augmented, context);
            walker.visit(*value, context);
            walker.bind(
                *target,
                BindingKind::AugmentedAssignment,
                name,
                context.binds(BindingKind::AugmentedAssignment),
            );
        } else {
            walker.visit(*target, context);
            walker.visit(*value, context);
        }
    }
    if let Stmt::AnnAssign {
        target,
        annotation,
        value,
        simple,
    } = statement
    {
        let kind = if value.is_some() {
            BindingKind::AnnotatedAssignment
        } else {
            BindingKind::Declaration
        };
        if let Some(value) = value {
            walker.visit(*value, context);
        }
        if value.is_none() && *simple == 0 && walker.is_name(*target).is_some() {
            walker.locate(*target, context.scope);
        } else {
            walker.visit(*target, context.binds(kind));
        }
        let annotated = definition::annotation(walker, node, context);
        walker.visit(*annotation, annotated);
    }
    if let Stmt::TypeAlias {
        name,
        type_params,
        value,
    } = statement
    {
        let inner = definition::type_parameters(walker, node, *type_params, context);
        let alias = walker.open(ScopeKind::TypeAlias, node, inner);
        walker.visit(*value, alias.names_types(true));
        walker.visit(*name, context.binds(BindingKind::TypeAlias));
    }
}

fn branch(walker: &mut Walker<'_>, statement: &Stmt, context: Context) {
    match statement {
        Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. } => {
            repeat(walker, statement, context);
        }
        Stmt::If { test, body, orelse } => {
            walker.visit(*test, context);
            let group = walker.draft.flow.group((orelse.len > 0).then_some(2));
            let chosen = walker.split(context, Split::Arm(group, Arm::If));
            walker.visit_all(*body, chosen);
            let other = walker.split(context, Split::Arm(group, Arm::If));
            walker.visit_all(*orelse, other);
        }
        Stmt::With { items, body, .. } | Stmt::AsyncWith { items, body, .. } => {
            let inner = walker.split(context, Split::Conditional);
            walker.draft.flow.leave_early(inner.branch);
            for (at, item) in walker.list(*items).iter().enumerate() {
                let entered = if at == 0 { context } else { inner };
                walker.visit(*item, entered.binds(BindingKind::With));
            }
            walker.visit_all(*body, inner);
        }
        Stmt::Match { subject, cases } => {
            walker.visit(*subject, context);
            let cases = walker.list(*cases);
            let exhaustive = cases.last().is_some_and(|case| is_wildcard(walker, *case));
            let group = walker.draft.flow.group(exhaustive.then_some(cases.len()));
            for case in cases {
                let arm = walker.split(context, Split::Arm(group, Arm::Case));
                if is_guarded(walker, *case) {
                    walker.draft.flow.leave_early(arm.branch);
                }
                walker.visit(*case, arm);
            }
        }
        Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        } => attempt(
            walker,
            [*body, *handlers, *orelse, *finalbody],
            Arm::Handler,
            context,
        ),
        Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        } => attempt(
            walker,
            [*body, *handlers, *orelse, *finalbody],
            Arm::StarHandler,
            context,
        ),
        Stmt::FunctionDef { .. }
        | Stmt::AsyncFunctionDef { .. }
        | Stmt::ClassDef { .. }
        | Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::Assign { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::AugAssign { .. }
        | Stmt::AnnAssign { .. }
        | Stmt::Raise { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::ImportFrom { .. }
        | Stmt::Global { .. }
        | Stmt::Nonlocal { .. }
        | Stmt::Expr { .. }
        | Stmt::Pass
        | Stmt::Break
        | Stmt::Continue => {}
    }
}

fn repeat(walker: &mut Walker<'_>, statement: &Stmt, context: Context) {
    if let Stmt::For {
        target,
        iter,
        body,
        orelse,
        ..
    }
    | Stmt::AsyncFor {
        target,
        iter,
        body,
        orelse,
        ..
    } = statement
    {
        walker.visit(*iter, context);
        let region = walker.split(context, Split::Loop);
        let inner = walker.split(region, Split::Body);
        walker.visit(*target, inner.binds(BindingKind::For));
        walker.visit_all(*body, inner);
        let finished = walker.split(context, Split::Conditional);
        walker.visit_all(*orelse, finished);
    }
    if let Stmt::While { test, body, orelse } = statement {
        let region = walker.split(context, Split::Loop);
        walker.visit(*test, region);
        let inner = walker.split(region, Split::Body);
        walker.visit_all(*body, inner);
        let finished = walker.split(context, Split::Conditional);
        walker.visit_all(*orelse, finished);
    }
}

fn attempt(
    walker: &mut Walker<'_>,
    [body, handlers, orelse, last]: [NodeList; 4],
    arm: Arm,
    context: Context,
) {
    let handlers = walker.list(handlers);
    let group = walker.draft.flow.group(Some(1 + handlers.len()));
    let attempted = walker.split(context, Split::Arm(group, Arm::TryBody));
    walker.visit_all(body, attempted);
    for handler in handlers {
        let handling = walker.split(context, Split::Arm(group, arm));
        walker.visit(*handler, handling);
    }
    let succeeded = walker.split(context, Split::Arm(group, Arm::TryElse));
    walker.visit_all(orelse, succeeded);
    let finally = walker.split(context, Split::Arm(group, Arm::Finally));
    walker.visit_all(last, finally);
}

pub(crate) fn handler(
    walker: &mut Walker<'_>,
    node: NodeId,
    handler: &ExceptHandler,
    context: Context,
) {
    let ExceptHandler::ExceptHandler { type_, name, body } = handler;
    if let Some(caught) = type_ {
        walker.visit(*caught, context);
    }
    if let Some(name) = name {
        walker.bind(node, BindingKind::ExceptHandler, *name, context);
    }
    walker.visit_all(*body, context);
    if let Some(name) = name {
        walker.bind(node, BindingKind::HandlerEnd, *name, context);
    }
}

fn is_guarded(walker: &Walker<'_>, case: NodeId) -> bool {
    matches!(walker.ast.kind(case), NodeKind::MatchCase(case) if case.guard.is_some())
}

fn is_wildcard(walker: &Walker<'_>, case: NodeId) -> bool {
    let NodeKind::MatchCase(case) = walker.ast.kind(case) else {
        return false;
    };
    case.guard.is_none()
        && matches!(
            walker.ast.kind(case.pattern),
            NodeKind::Pattern(Pattern::MatchAs { pattern: None, .. })
        )
}

fn import(walker: &mut Walker<'_>, names: NodeList, context: Context) {
    let ast = walker.ast;
    for node in walker.list(names) {
        let NodeKind::Alias(alias) = ast.kind(*node) else {
            continue;
        };
        walker.locate(*node, context.scope);
        let path = ast.identifier(alias.name);
        let bound = alias
            .asname
            .map_or_else(|| path.clone(), |name| ast.identifier(name));
        walker.draft.typing.import(&path, &bound);
        let kind = walker.import(Import::Module {
            path: path.into_owned(),
            renamed: alias.asname.is_some(),
        });
        walker.bind(*node, kind, alias.asname.unwrap_or(alias.name), context);
    }
}

fn import_from(
    walker: &mut Walker<'_>,
    statement: NodeId,
    (module, level): (Option<TextRange>, u32),
    names: NodeList,
    context: Context,
) {
    let ast = walker.ast;
    let module = module.map(|module| ast.identifier(module).into_owned());
    let absolute = module.clone().filter(|_| level == 0);
    for node in walker.list(names) {
        let NodeKind::Alias(alias) = ast.kind(*node) else {
            continue;
        };
        walker.locate(*node, context.scope);
        let name = ast.identifier(alias.name);
        if name == "*" {
            walker.draft.typing.import_star(absolute.as_deref());
            walker.draft.stars.push(StarImport {
                level,
                module: module.clone(),
                node: statement,
                scope: context.scope,
            });
            continue;
        }
        let bound = alias
            .asname
            .map_or_else(|| name.clone(), |name| ast.identifier(name));
        walker
            .draft
            .typing
            .import_member(absolute.as_deref(), &name, &bound);
        if let Some(renamed) = alias.asname
            && let Some(special) = walker.draft.specials.get(name.as_ref()).copied()
        {
            let renamed = ast.identifier(renamed).into_owned();
            walker.draft.specials.insert(renamed, special);
        }
        let kind = walker.import(Import::Member {
            level,
            module: module.clone(),
            name: name.into_owned(),
        });
        walker.bind(*node, kind, alias.asname.unwrap_or(alias.name), context);
    }
}

fn declare(
    walker: &mut Walker<'_>,
    node: NodeId,
    kind: DeclarationKind,
    names: IdentifierList,
    context: Context,
) {
    for range in walker.identifiers(names) {
        let name = walker.intern(*range, context.scope);
        walker.draft.declarations.push(Declaration {
            kind,
            name,
            range: *range,
            node,
            scope: context.scope,
        });
    }
}
