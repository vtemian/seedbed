use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, UnaryOperator};
use seedbed_python_ast::{Field, NodeType};
use seedbed_python_semantic::{Binding, BindingKind, Place, ScopeId};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::constant_values;
use crate::ruff::reached_binding;
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MISSING_MAXSPLIT_ARG: Rule = Rule {
    name: "missing-maxsplit-arg",
    summary: "a string split fully to read the first or last part",
    advice: "pass maxsplit=1, with rsplit for the last part",
    origin: Origin::Ruff("PLC0207"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Subscript) {
        if is_wasteful(file, site) {
            let message = "string is split more times than necessary: pass maxsplit=1".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_wasteful(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let ast = site.ast;
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(site.node) else {
        return false;
    };
    if !is_an_end(site, *slice) {
        return false;
    }
    let Some(call) = call_arguments::call(ast, *value) else {
        return false;
    };
    let Some(receiver) = split_receiver(site, call.func) else {
        return false;
    };
    is_string(file, site, origin(site, receiver))
        && call.argument("maxsplit", 1).is_none()
        && !unpacks_maxsplit(site, call)
}

fn is_an_end(site: Site<'_>, slice: NodeId) -> bool {
    let ast = site.ast;
    let small = |node| constant_values::integer(ast, node).and_then(|value| value.small());
    if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::USub,
        operand,
    }) = ast.kind(slice)
    {
        return matches!(small(*operand), Some(0 | 1));
    }
    small(slice) == Some(0)
}

fn split_receiver(site: Site<'_>, func: NodeId) -> Option<NodeId> {
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(func) else {
        return None;
    };
    matches!(site.ast.identifier(*attr).as_ref(), "split" | "rsplit").then_some(*value)
}

fn origin(site: Site<'_>, receiver: NodeId) -> NodeId {
    let mut node = receiver;
    loop {
        let kind = site.ast.kind(node);
        if let NodeKind::Expr(Expr::Subscript { value, .. }) = kind {
            node = *value;
        } else if let NodeKind::Expr(Expr::Call { func, .. }) = kind
            && let Some(value) = split_receiver(site, *func)
        {
            node = value;
        } else {
            return node;
        }
    }
}

fn unpacks_maxsplit(site: Site<'_>, call: Call<'_>) -> bool {
    let ast = site.ast;
    call.keywords.iter().any(|keyword| {
        call_arguments::keyword_parts(ast, *keyword).is_some_and(|(_, value)| {
            matches!(ast.kind(value), NodeKind::Expr(Expr::Dict { keys, .. })
            if ast.optional_list(*keys).iter().flatten().any(|key| {
                constant_values::text(ast, *key).is_some_and(|key| key == "maxsplit")
            }))
        })
    })
}

fn is_string(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    let kind = site.ast.kind(node);
    let binding = if matches!(kind, NodeKind::Expr(Expr::Name { .. })) {
        reached_binding::only(file, site.place(node)).map(|id| file.semantic.binding(id))
    } else if matches!(kind, NodeKind::Expr(Expr::Attribute { .. })) {
        class_member(file, site, node)
    } else {
        return matches!(
            kind,
            NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Str)
        );
    };
    binding
        .is_some_and(|binding| typed_bindings::is_of(file, site.place(node), binding, Wanted::Str))
}

fn class_member<'file>(
    file: &FileContext<'file>,
    site: Site<'_>,
    attribute: NodeId,
) -> Option<&'file Binding> {
    let mut head = attribute;
    let mut tail = Vec::new();
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(head) {
        tail.push(*attr);
        head = *value;
    }
    let head = reached_binding::resolve(file, site.place(head))?;
    let mut binding = file.semantic.binding(head.id);
    for attr in tail.into_iter().rev() {
        let scope = class_scope(file, binding)?;
        binding = member(file, scope, &site.ast.identifier(attr))?;
    }
    Some(binding)
}

fn class_scope(file: &FileContext<'_>, binding: &Binding) -> Option<ScopeId> {
    if binding.kind != BindingKind::Class || binding.place.quoted.is_some() {
        return None;
    }
    let first = file
        .ast
        .children(binding.place.node)
        .find(|child| file.ast.field(*child) == Some(Field::Body))?;
    file.semantic.scope_of(Place::file(first))
}

fn member<'file>(file: &FileContext<'file>, scope: ScopeId, name: &str) -> Option<&'file Binding> {
    let symbol = file.semantic.symbol_named(scope, name)?;
    let bindings = &file.semantic.symbol(symbol).bindings;
    let mut found = bindings.iter().map(|id| file.semantic.binding(*id));
    found
        .clone()
        .rfind(|binding| binding.kind != BindingKind::Declaration)
        .or_else(|| found.next_back())
}
