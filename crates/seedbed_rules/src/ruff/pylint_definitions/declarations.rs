use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{
    BindingKind, Declaration, DeclarationKind, NameId, Place, ScopeId, ScopeKind,
};

use crate::diagnostic::Diagnostics;
use crate::message::Message;
use crate::ruff::method_kind;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const LOAD_BEFORE_GLOBAL_DECLARATION: Rule = Rule {
    name: "load-before-global-declaration",
    summary: "a name used before its global declaration",
    advice: "move the global declaration above the first use",
    origin: Origin::Ruff("PLE0118"),
    exempt_roles: &[],
    check: Check::File(check_load),
};

pub(super) const NONLOCAL_AND_GLOBAL: Rule = Rule {
    name: "nonlocal-and-global",
    summary: "a name declared both nonlocal and global",
    advice: "keep one of the two declarations",
    origin: Origin::Ruff("PLE0115"),
    exempt_roles: &[],
    check: Check::File(check_both),
};

pub(super) const NONLOCAL_WITHOUT_BINDING: Rule = Rule {
    name: "nonlocal-without-binding",
    summary: "a nonlocal name that no enclosing function binds",
    advice: "bind the name in an enclosing function or remove the declaration",
    origin: Origin::Ruff("PLE0117"),
    exempt_roles: &[],
    check: Check::File(check_unbound),
};

type Globals = HashMap<(ScopeId, NameId), TextRange>;

fn globals(file: &FileContext<'_>) -> Globals {
    let mut found = Globals::new();
    for declaration in file.semantic.declarations() {
        if declaration.kind == DeclarationKind::Global {
            let range = found
                .entry((declaration.scope, declaration.name))
                .or_insert(declaration.range);
            if range.start < declaration.range.start {
                *range = declaration.range;
            }
        }
    }
    found
}

fn statement_start(file: &FileContext<'_>, declaration: &Declaration) -> usize {
    file.ast.range(declaration.node).start
}

fn check_load(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut declared: HashMap<(&str, ScopeId), usize> = HashMap::new();
    for declaration in file.semantic.declarations() {
        if declaration.kind == DeclarationKind::Global {
            let key = (file.ast.text(declaration.range), declaration.scope);
            let at = statement_start(file, declaration);
            let last = declared.entry(key).or_insert(at);
            *last = at.max(*last);
        }
    }
    if declared.is_empty() {
        return;
    }
    let is_deferred = target_version::defers_annotations(file);
    for node in file.ast.of_kind(NodeType::Name) {
        let range = file.ast.range(node);
        let written = file.ast.text(range);
        let Some(scope) = load_scope(file, node) else {
            continue;
        };
        if let Some(at) = declared.get(&(written, scope))
            && range.start < *at
            && !is_in_header(file, node)
        {
            let line = file.place.lines.position(*at).line;
            let message = Message::from(format!("{written} is used before the global declaration"))
                .line(" on line ", line);
            if is_deferred && is_variable_annotation(file, node) {
                found.push(file, node, message.clone());
            }
            found.push(file, node, message);
        }
    }
}

fn load_scope(file: &FileContext<'_>, node: NodeId) -> Option<ScopeId> {
    let mut scope = file
        .semantic
        .scope_of(Place::file(walrus(file, node).unwrap_or(node)))?;
    while file.semantic.scope(scope).kind == ScopeKind::Annotation {
        scope = file.semantic.scope(scope).parent?;
    }
    Some(scope)
}

fn walrus(file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
    let parent = file.ast.parent(node)?;
    let NodeKind::Expr(Expr::NamedExpr { target, .. }) = file.ast.kind(parent) else {
        return None;
    };
    (target.0 == node.0).then_some(parent)
}

fn is_variable_annotation(file: &FileContext<'_>, node: NodeId) -> bool {
    file.ast.parent(node).is_some_and(|parent| {
        matches!(
            file.ast.kind(parent),
            NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) if annotation.0 == node.0
        )
    })
}

fn is_in_header(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut child = node;
    let mut is_annotated = false;
    while let Some(parent) = file.ast.parent(child) {
        let kind = file.ast.kind(parent);
        is_annotated |= matches!(kind, NodeKind::Arg(_));
        if let NodeKind::Stmt(statement) = kind {
            return is_header_part(file, statement, child, is_annotated);
        }
        child = parent;
    }
    false
}

fn is_header_part(
    file: &FileContext<'_>,
    statement: &Stmt,
    part: NodeId,
    is_annotated: bool,
) -> bool {
    let holds = |list: NodeList| file.ast.list(list).iter().any(|item| item.0 == part.0);
    if let Stmt::FunctionDef {
        returns,
        type_params,
        ..
    }
    | Stmt::AsyncFunctionDef {
        returns,
        type_params,
        ..
    } = statement
    {
        return is_annotated
            || returns.is_some_and(|returns| returns.0 == part.0)
            || holds(*type_params);
    }
    if let Stmt::ClassDef { decorator_list, .. } = statement {
        return !holds(*decorator_list);
    }
    false
}

fn check_both(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut declared = None;
    for declaration in file.semantic.declarations() {
        if declaration.kind != DeclarationKind::Nonlocal {
            continue;
        }
        let declared = declared.get_or_insert_with(|| globals(file));
        if let Some(range) = declared.get(&(declaration.scope, declaration.name)) {
            let written = file.ast.text(declaration.range);
            let message = format!("{written} is both nonlocal and global");
            found.push_range(&file.place, *range, message);
        }
    }
}

#[derive(Default)]
struct Bound {
    names: HashMap<(ScopeId, NameId), usize>,
    parameters: HashMap<(ScopeId, NameId), usize>,
}

impl Bound {
    fn of(file: &FileContext<'_>) -> Self {
        let mut bound = Self::default();
        for (_, binding) in file.semantic.bindings() {
            let start = binding.range.start;
            bound.add(binding.scope, binding.name, start);
            bound.add(binding.written_in, binding.name, start);
            if binding.kind == BindingKind::Parameter {
                bound
                    .parameters
                    .insert((binding.written_in, binding.name), start);
            }
        }
        for ((scope, name), range) in globals(file) {
            bound.add(scope, name, range.start);
        }
        bound
    }

    fn add(&mut self, scope: ScopeId, name: NameId, start: usize) {
        let first = self.names.entry((scope, name)).or_insert(start);
        *first = start.min(*first);
    }

    fn encloses(&self, file: &FileContext<'_>, declaration: &Declaration) -> bool {
        let semantic = file.semantic;
        let own = semantic.scope(declaration.scope);
        let before = (own.kind == ScopeKind::Class).then(|| statement_start(file, declaration));
        let is_cell = file.ast.text(declaration.range) == "__class__";
        let mut next = own.parent;
        let mut is_visited_whole = false;
        let mut is_method = is_method(file, declaration.scope);
        while let Some(id) = next {
            let scope = semantic.scope(id);
            next = scope.parent;
            let is_hidden = matches!(scope.kind, ScopeKind::Module | ScopeKind::Class);
            let start = self.names.get(&(id, declaration.name));
            let is_bound = start.is_some_and(|start| {
                is_visited_whole || before.is_none_or(|before| *start < before)
            });
            if (is_cell && is_method) || (!is_hidden && is_bound) {
                return true;
            }
            is_method |= self::is_method(file, id);
            is_visited_whole |= matches!(scope.kind, ScopeKind::Function | ScopeKind::Lambda);
        }
        false
    }
}

fn is_method(file: &FileContext<'_>, scope: ScopeId) -> bool {
    let scope = file.semantic.scope(scope);
    matches!(scope.kind, ScopeKind::Function | ScopeKind::Lambda)
        && method_kind::parent_scope(file, scope.place.node) == Some(ScopeKind::Class)
}

fn check_unbound(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut nonlocals: Vec<&Declaration> = file
        .semantic
        .declarations()
        .filter(|declaration| declaration.kind == DeclarationKind::Nonlocal)
        .collect();
    if nonlocals.is_empty() {
        return;
    }
    nonlocals.sort_by_key(|declaration| (declaration.scope, statement_start(file, declaration)));
    let mut bound = Bound::of(file);
    for declaration in nonlocals {
        if file.semantic.scope(declaration.scope).kind == ScopeKind::Module
            || bound
                .parameters
                .contains_key(&(declaration.scope, declaration.name))
        {
            continue;
        }
        if bound.encloses(file, declaration) {
            let start = statement_start(file, declaration);
            bound.add(declaration.scope, declaration.name, start);
        } else if let NodeKind::Stmt(_) = file.ast.kind(declaration.node) {
            let written = file.ast.text(declaration.range);
            let message = format!("nonlocal name {written} found without a binding");
            found.push_range(&file.place, declaration.range, message);
        }
    }
}
