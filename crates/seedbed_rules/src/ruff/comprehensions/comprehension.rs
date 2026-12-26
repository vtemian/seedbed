use seedbed_python::{Comprehension, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_COMPREHENSION: Rule = Rule {
    name: "unnecessary-comprehension",
    summary: "a comprehension that copies its iterable",
    advice: "call list, set or dict on the iterable",
    origin: Origin::Ruff("C416"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::ListComp) {
        if let NodeKind::Expr(Expr::ListComp { elt, generators }) = site.ast.kind(site.node)
            && copies(file, site, *elt, site.ast.list(*generators))
        {
            report(file, site, "list", found);
        }
    }
    for site in sites::of_kind(file, NodeType::SetComp) {
        if let NodeKind::Expr(Expr::SetComp { elt, generators }) = site.ast.kind(site.node)
            && copies(file, site, *elt, site.ast.list(*generators))
        {
            report(file, site, "set", found);
        }
    }
    for site in sites::of_kind(file, NodeType::DictComp) {
        if copies_pairs(site) {
            report(file, site, "dict", found);
        }
    }
}

fn report(file: &FileContext<'_>, site: Site<'_>, kind: &str, found: &mut Diagnostics) {
    if shared::builtin_is_visible(file, site, site.node, kind) {
        let message = format!("unnecessary {kind} comprehension (rewrite using `{kind}()`)");
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn plain<'file>(ast: &'file Ast, generators: &[NodeId]) -> Option<&'file Comprehension> {
    let [only] = generators else {
        return None;
    };
    let NodeKind::Comprehension(comprehension) = ast.kind(*only) else {
        return None;
    };
    let is_plain = ast.list(comprehension.ifs).is_empty() && comprehension.is_async == 0;
    is_plain.then_some(comprehension)
}

fn name(ast: &Ast, node: NodeId) -> Option<std::borrow::Cow<'_, str>> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id))
}

fn same_name(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    name(ast, left).is_some_and(|found| name(ast, right) == Some(found))
}

fn pair(ast: &Ast, node: NodeId) -> Option<[NodeId; 2]> {
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) else {
        return None;
    };
    <[NodeId; 2]>::try_from(ast.list(*elts).to_vec()).ok()
}

fn copies(file: &FileContext<'_>, site: Site<'_>, element: NodeId, generators: &[NodeId]) -> bool {
    let ast = site.ast;
    let Some(comprehension) = plain(ast, generators) else {
        return false;
    };
    let target = comprehension.target;
    if !is_dict_items(file, site, comprehension.iter) {
        return same_name(ast, element, target);
    }
    if same_name(ast, element, target) {
        return true;
    }
    let targets = match ast.kind(target) {
        NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) => ast.list(*elts),
        NodeKind::Expr(_)
        | NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => return false,
    };
    let (&[key, value], Some([first, second])) = (targets, pair(ast, element)) else {
        return false;
    };
    same_name(ast, key, first) && same_name(ast, value, second)
}

fn is_dict_items(file: &FileContext<'_>, site: Site<'_>, iterable: NodeId) -> bool {
    let Some(call) = shared::call(site.ast, iterable) else {
        return false;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return false;
    };
    site.ast.identifier(*attr) == "items"
        && matches!(site.ast.kind(*value), NodeKind::Expr(Expr::Name { .. }))
        && typed_bindings::names(file, site.place(*value), Wanted::Dict)
}

fn copies_pairs(site: Site<'_>) -> bool {
    let ast = site.ast;
    let NodeKind::Expr(Expr::DictComp {
        key,
        value,
        generators,
    }) = ast.kind(site.node)
    else {
        return false;
    };
    let Some(comprehension) = plain(ast, ast.list(*generators)) else {
        return false;
    };
    let Some([first, second]) = pair(ast, comprehension.target) else {
        return false;
    };
    same_name(ast, first, *key) && same_name(ast, second, *value)
}
