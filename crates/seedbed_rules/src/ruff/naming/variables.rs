use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Pattern, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{
    BindingKind, DeclarationKind, Place, QualifiedName, ScopeId, ScopeKind,
};

use super::casing::{is_ignored, is_lowercase, is_mixed_case};
use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::class_bases::{self, Kin};
use crate::ruff::constant_values;
use crate::ruff::seen_name::{self, When};
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_LOWERCASE_VARIABLE_IN_FUNCTION: Rule = Rule {
    name: "non-lowercase-variable-in-function",
    summary: "a variable in a function that is not lower case",
    advice: "write the name in snake_case",
    origin: Origin::Ruff("N806"),
    exempt_roles: &[],
    check: Check::File(function_variables),
};

pub(super) const MIXED_CASE_VARIABLE_IN_CLASS_SCOPE: Rule = Rule {
    name: "mixed-case-variable-in-class-scope",
    summary: "a mixedCase variable in a class body",
    advice: "write the name in snake_case",
    origin: Origin::Ruff("N815"),
    exempt_roles: &[],
    check: Check::File(class_variables),
};

pub(super) const MIXED_CASE_VARIABLE_IN_GLOBAL_SCOPE: Rule = Rule {
    name: "mixed-case-variable-in-global-scope",
    summary: "a mixedCase variable at module level",
    advice: "write the name in snake_case",
    origin: Origin::Ruff("N816"),
    exempt_roles: &[],
    check: Check::File(global_variables),
};

struct Stored<'file> {
    node: NodeId,
    range: TextRange,
    name: Cow<'file, str>,
}

struct Scoped {
    id: ScopeId,
    kind: ScopeKind,
    owner: NodeId,
}

fn stored<'file>(file: &FileContext<'file>) -> impl Iterator<Item = Stored<'file>> {
    let ast = file.ast;
    let kinds = &[
        NodeType::Name,
        NodeType::MatchAs,
        NodeType::MatchStar,
        NodeType::MatchMapping,
    ];
    ast.of_kinds(kinds).filter_map(move |node| {
        let range = stored_at(ast, node)?;
        let is_name = matches!(ast.kind(node), NodeKind::Expr(_));
        Some(Stored {
            node,
            range: if is_name { ast.range(node) } else { range },
            name: ast.identifier(range),
        })
    })
}

fn stored_at(ast: &Ast, node: NodeId) -> Option<TextRange> {
    if let NodeKind::Expr(Expr::Name {
        id,
        ctx: ExprContext::Store,
    }) = ast.kind(node)
    {
        return Some(*id);
    }
    if let NodeKind::Pattern(Pattern::MatchAs { name, .. } | Pattern::MatchStar { name }) =
        ast.kind(node)
    {
        return *name;
    }
    if let NodeKind::Pattern(Pattern::MatchMapping { rest, .. }) = ast.kind(node) {
        return *rest;
    }
    None
}

fn scoped(file: &FileContext<'_>, node: NodeId) -> Option<Scoped> {
    let located = if matches!(file.ast.kind(node), NodeKind::Pattern(_)) {
        statement_of(file.ast, node)?
    } else {
        walrus_value(file.ast, node).unwrap_or(node)
    };
    let id = file.semantic.scope_of(Place::file(located))?;
    let scope = file.semantic.scope(id);
    Some(Scoped {
        id,
        kind: scope.kind,
        owner: scope.place.node,
    })
}

fn walrus_value(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let NodeKind::Expr(Expr::NamedExpr { target, value }) = ast.kind(ast.parent(node)?) else {
        return None;
    };
    (target.0 == node.0).then_some(*value)
}

fn statement_of(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let mut next = Some(node);
    while let Some(node) = next {
        if matches!(ast.kind(node), NodeKind::Stmt(_)) {
            return Some(node);
        }
        next = ast.parent(node);
    }
    None
}

fn function_variables(file: &FileContext<'_>, found: &mut Diagnostics) {
    let globals = declared_globals(file);
    for variable in stored(file) {
        let name = &variable.name;
        if is_lowercase(name) || is_ignored(name) {
            continue;
        }
        let Some(scope) = scoped(file, variable.node) else {
            continue;
        };
        if scope.kind != ScopeKind::Function
            || globals
                .get(&(scope.id, Cow::Borrowed(name.as_ref())))
                .is_some_and(|held| held.covers(variable.range.start))
            || is_exempt_in_function(file, &variable)
        {
            continue;
        }
        let message = format!("variable `{name}` in function should be lowercase");
        found.push_range(&file.place, variable.range, message);
    }
}

fn class_variables(file: &FileContext<'_>, found: &mut Diagnostics) {
    for variable in stored(file) {
        let name = &variable.name;
        if !is_mixed_case(name) || is_ignored(name) {
            continue;
        }
        let Some(scope) = scoped(file, variable.node) else {
            continue;
        };
        if scope.kind != ScopeKind::Class
            || is_named_tuple(file, variable.node)
            || is_typed_dict_class(file, scope.owner)
        {
            continue;
        }
        let message = format!("variable `{name}` in class scope should not be mixedCase");
        found.push_range(&file.place, variable.range, message);
    }
}

fn global_variables(file: &FileContext<'_>, found: &mut Diagnostics) {
    for variable in stored(file) {
        let name = &variable.name;
        if !is_mixed_case(name) || is_ignored(name) {
            continue;
        }
        let is_global = scoped(file, variable.node).is_some_and(|it| it.kind == ScopeKind::Module);
        if !is_global || is_named_tuple(file, variable.node) {
            continue;
        }
        let message = format!("variable `{name}` in global scope should not be mixedCase");
        found.push_range(&file.place, variable.range, message);
    }
}

struct Held {
    from: usize,
    until: usize,
}

impl Held {
    fn covers(&self, at: usize) -> bool {
        self.from < at && at < self.until
    }
}

type Globals<'file> = HashMap<(ScopeId, Cow<'file, str>), Held>;

fn declared_globals<'file>(file: &FileContext<'file>) -> Globals<'file> {
    let mut found = Globals::new();
    for declaration in file.semantic.declarations() {
        if declaration.kind == DeclarationKind::Global {
            let name = file.ast.identifier(declaration.range);
            let at = file.ast.range(declaration.node).start;
            let held = found.entry((declaration.scope, name)).or_insert(Held {
                from: at,
                until: usize::MAX,
            });
            held.from = at.min(held.from);
        }
    }
    if !found.is_empty() {
        end_at_deletions(file, &mut found);
    }
    found
}

fn end_at_deletions<'file>(file: &FileContext<'file>, globals: &mut Globals<'file>) {
    for (_, binding) in file.semantic.bindings() {
        if binding.kind != BindingKind::Deletion || binding.place.quoted.is_some() {
            continue;
        }
        let owner = file.semantic.scope(binding.written_in).place.node;
        let statement = file.ast.enclosing_statement(binding.place.node);
        let parent = statement.and_then(|statement| file.ast.parent(statement));
        if parent.is_none_or(|parent| parent.0 != owner.0) {
            continue;
        }
        let name = Cow::Borrowed(file.semantic.name(binding.name));
        if let Some(held) = globals.get_mut(&(binding.written_in, name))
            && held.from < binding.range.start
        {
            held.until = held.until.min(binding.range.start);
        }
    }
}

fn assigned_value(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::Assign { value, .. }) = ast.kind(statement_of(ast, node)?) else {
        return None;
    };
    Some(*value)
}

fn called_name(file: &FileContext<'_>, value: NodeId) -> Option<QualifiedName> {
    let call = call_arguments::call(file.ast, value)?;
    seen_name::qualified_name(file, Place::file(call.func))
}

fn is_named_tuple(file: &FileContext<'_>, node: NodeId) -> bool {
    assigned_value(file.ast, node)
        .and_then(|value| called_name(file, value))
        .is_some_and(|name| {
            name.is("collections.namedtuple")
                || typing_places::typing_member(&name) == Some("NamedTuple")
        })
}

fn is_typed_dict_class(file: &FileContext<'_>, class: NodeId) -> bool {
    class_bases::any_base(file, (class, When::Read, Kin::TypedDict), |base, when| {
        let base = class_bases::subscripted(file.ast, base);
        typing_places::is_typing_when(file, (Place::file(base), when), "TypedDict")
    })
}

fn is_exempt_in_function(file: &FileContext<'_>, variable: &Stored<'_>) -> bool {
    let ast = file.ast;
    let Some(statement) = statement_of(ast, variable.node) else {
        return false;
    };
    if let NodeKind::Stmt(Stmt::Assign { value, .. }) = ast.kind(statement) {
        let member = called_name(file, *value);
        let member = member.as_ref().and_then(typing_places::typing_member);
        return matches!(member, Some("TypedDict" | "TypeVar" | "NewType"))
            || is_named_tuple(file, variable.node)
            || is_model_import(file, *value, &variable.name);
    }
    if let NodeKind::Stmt(Stmt::AnnAssign {
        annotation, value, ..
    }) = ast.kind(statement)
    {
        return typing_places::annotates(file, (statement, *annotation), "TypeAlias")
            || value.is_some_and(|value| is_model_import(file, value, &variable.name));
    }
    matches!(ast.kind(statement), NodeKind::Stmt(Stmt::TypeAlias { .. }))
}

fn is_model_import(file: &FileContext<'_>, value: NodeId, name: &str) -> bool {
    let ast = file.ast;
    let Some(call) = call_arguments::call(ast, value) else {
        return false;
    };
    if call.args.is_empty() && call.keywords.is_empty() {
        return false;
    }
    if last_written(ast, call.func).is_some_and(|last| last == "get_model") {
        let position = call.args.len().saturating_sub(1);
        if let Some(model) = call.argument("model_name", position)
            && constant_values::text(ast, model).is_none_or(|text| text == name)
        {
            return true;
        }
    }
    called_name(file, value)
        .is_some_and(|called| called.is("django.utils.module_loading.import_string"))
        && call
            .argument("dotted_path", 0)
            .and_then(|path| constant_values::text(ast, path))
            .and_then(|path| path.rsplit_once('.').map(|(_, model)| model == name))
            .unwrap_or_default()
}

fn last_written(ast: &Ast, mut node: NodeId) -> Option<Cow<'_, str>> {
    let range = if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(node) {
        *attr
    } else if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) {
        *id
    } else {
        return None;
    };
    let last = ast.identifier(range);
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = ast.kind(node) {
        node = *value;
    }
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. })).then_some(last)
}
