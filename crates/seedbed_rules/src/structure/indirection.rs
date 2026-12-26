use std::collections::{HashMap, HashSet};

use seedbed_project::{DefinitionId, ProjectIndex};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field};

use crate::diagnostic::ProjectDiagnostics;
use crate::house::cognitive_complexity::{self, MAX_SCORE};
use crate::house::function_size::{MAX_LINES, MAX_LOCALS, body_lines, local_names, text_lines};
use crate::house::nesting::too_deep;
use crate::measures::{
    MAX_BRANCHES, MAX_COMPLEXITY, MAX_RETURNS, MAX_STATEMENTS, branches, cyclomatic_complexity,
    has_yield, returns, statements,
};
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};
use crate::structure::function::{Function, functions, is_stub, only_call};
use crate::structure::inlined::{bound_parameters, is_shadowed};

pub(crate) const INDIRECTION: Rule = Rule {
    name: "indirection",
    summary: "second helper of a chain of single calls that fits in the first",
    advice: "write the body of the second helper in the function that calls it",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

#[derive(Clone, Copy)]
struct Helper<'run> {
    function: Function<'run>,
    caller: Function<'run>,
    call: NodeId,
}

type Helpers<'run> = HashMap<DefinitionId, Helper<'run>>;
type Roots = HashMap<DefinitionId, DefinitionId>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Discarded,
    Named,
    Returned,
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let outer: HashMap<DefinitionId, Function<'_>> = functions(project)
        .filter(is_module_function)
        .map(|function| (function.id, function))
        .collect();
    let helpers: Helpers<'_> = outer
        .values()
        .filter_map(|function| helper(project.index, &outer, *function))
        .map(|helper| (helper.function.id, helper))
        .collect();
    let roots = roots(&helpers);
    let recursive = recursive_roots(project, &roots);
    let scores = chain_scores(&outer, &roots);
    for child in helpers.values() {
        let Some(parent) = helpers.get(&child.caller.id) else {
            continue;
        };
        let root = roots.get(&child.function.id);
        let is_open = |root: &DefinitionId| {
            !recursive.contains(root) && scores.get(root).is_some_and(|score| *score <= MAX_SCORE)
        };
        if !root.is_some_and(is_open) || !can_inline(child) {
            continue;
        }
        let (first, second, third) = (
            parent.caller.name,
            parent.function.name,
            child.function.name,
        );
        let message = format!("{first} -> {second} -> {third}: inline {third} into {second}");
        found.push_named(child.function.file, child.call, third, message);
    }
}

fn is_module_function(function: &Function<'_>) -> bool {
    let FileContext { ast, semantic, .. } = function.file;
    let node = function.definition.node;
    if ast.parent(node).map(|parent| parent.0) != Some(ast.root().0) {
        return false;
    }
    let Some(symbol) = semantic.symbol_named(semantic.module_scope(), function.name) else {
        return false;
    };
    let bindings = &semantic.symbol(symbol).bindings;
    let mut bindings = bindings.iter().map(|id| semantic.binding(*id));
    let is_last = bindings.clone().next_back().map(|last| last.place.node.0) == Some(node.0);
    is_last && bindings.all(|binding| binding.written_in == binding.scope)
}

fn helper<'run>(
    index: &ProjectIndex,
    outer: &HashMap<DefinitionId, Function<'run>>,
    function: Function<'run>,
) -> Option<Helper<'run>> {
    let ast = function.file.ast;
    if !function.definition.decorators.is_empty()
        || function.is_dunder()
        || is_stub(function.file, function.body)
        || is_exported(index, &function)
    {
        return None;
    }
    let site = only_call(index, &function)?;
    let caller = *outer.get(&site.function?)?;
    let is_direct = runs_in(ast, site.node, caller.definition.node);
    is_direct.then_some(Helper {
        function,
        caller,
        call: site.node,
    })
}

fn is_exported(index: &ProjectIndex, function: &Function<'_>) -> bool {
    let exports = index.file(function.definition.file).exports.as_ref();
    exports.is_some_and(|exports| {
        exports.names.iter().any(|name| name == function.name)
            || !exports.complete && !function.name.starts_with('_')
    })
}

fn runs_in(ast: &Ast, call: NodeId, function: NodeId) -> bool {
    let mut around = ast.parent(call);
    while let Some(node) = around {
        if ast.opens_scope(node) {
            return node.0 == function.0;
        }
        around = ast.parent(node);
    }
    false
}

fn roots(helpers: &Helpers<'_>) -> Roots {
    let mut roots = Roots::new();
    for start in helpers.keys() {
        let mut path = HashSet::new();
        let mut current = *start;
        let root = loop {
            if let Some(known) = roots.get(&current) {
                break *known;
            }
            let Some(helper) = helpers.get(&current) else {
                break current;
            };
            if !path.insert(current) {
                break current;
            }
            current = helper.caller.id;
        };
        roots.extend(path.into_iter().map(|one| (one, root)));
    }
    roots
}

fn chain_scores(
    outer: &HashMap<DefinitionId, Function<'_>>,
    roots: &Roots,
) -> HashMap<DefinitionId, usize> {
    let members: HashSet<DefinitionId> = roots.keys().chain(roots.values()).copied().collect();
    let mut scores = HashMap::new();
    for id in members {
        let Some(function) = outer.get(&id) else {
            continue;
        };
        let root = roots.get(&id).copied().unwrap_or(id);
        let score = cognitive_complexity::score(function.file.ast, function.definition.node);
        *scores.entry(root).or_default() += score;
    }
    scores
}

fn recursive_roots(project: &ProjectContext<'_>, roots: &Roots) -> HashSet<DefinitionId> {
    let index = project.index;
    let every: HashSet<DefinitionId> = roots.values().copied().collect();
    let mut members = HashMap::new();
    let ends = every.iter().map(|root| (*root, *root));
    let below = roots.iter().map(|(id, root)| (*id, *root));
    for (id, root) in ends.chain(below) {
        let definition = index.definition(id);
        members.insert((definition.file, definition.node.0), root);
    }
    let is_recursive = |root: &DefinitionId| {
        let name = &index.definition(*root).name;
        let calls = index.calls(name).iter();
        let mut callers = calls.filter_map(|site| {
            let ast = project.files[site.file.at()].ast;
            let caller = outermost(ast, index.definition(site.function?).node);
            members.get(&(site.file, caller.0))
        });
        index.is_half_read(name) || callers.any(|member| member == root)
    };
    every.iter().copied().filter(is_recursive).collect()
}

fn outermost(ast: &Ast, function: NodeId) -> NodeId {
    let mut outer = function;
    while let Some(around) = ast.enclosing_function(outer) {
        outer = around;
    }
    outer
}

fn can_inline(child: &Helper<'_>) -> bool {
    let ast = child.function.file.ast;
    let into = child.caller.definition.node;
    let from = child.function.definition.node;
    let Some(used) = use_of(ast, child) else {
        return false;
    };
    has_fitting_returns(ast, child.function, used)
        && !has_yield(ast, into)
        && !has_yield(ast, from)
        && !is_shadowed(child.function, child.caller)
        && fits(child, used)
}

fn use_of(ast: &Ast, child: &Helper<'_>) -> Option<Use> {
    let statement = ast.enclosing_statement(child.call)?;
    let is_in_the_body = ast.field(statement) == Some(Field::Body)
        && ast.parent(statement).map(|parent| parent.0) == Some(child.caller.definition.node.0);
    let (value, used) = result_of(ast, statement)?;
    let (value, is_awaited) = if let NodeKind::Expr(Expr::Await { value }) = ast.kind(value) {
        (*value, true)
    } else {
        (value, false)
    };
    let is_async = matches!(
        ast.kind(child.function.definition.node),
        NodeKind::Stmt(Stmt::AsyncFunctionDef { .. })
    );
    (is_in_the_body && value.0 == child.call.0 && is_awaited == is_async).then_some(used)
}

fn result_of(ast: &Ast, statement: NodeId) -> Option<(NodeId, Use)> {
    let NodeKind::Stmt(statement) = ast.kind(statement) else {
        return None;
    };
    if let Stmt::Expr { value } = statement {
        return Some((*value, Use::Discarded));
    }
    if let Stmt::Return { value } = statement {
        return value.map(|value| (value, Use::Returned));
    }
    let (target, value) = if let Stmt::Assign { targets, value, .. } = statement {
        let [target] = ast.list(*targets) else {
            return None;
        };
        (*target, *value)
    } else if let Stmt::AnnAssign { target, value, .. } = statement {
        (*target, (*value)?)
    } else {
        return None;
    };
    matches!(ast.kind(target), NodeKind::Expr(Expr::Name { .. })).then_some((value, Use::Named))
}

fn has_fitting_returns(ast: &Ast, function: Function<'_>, used: Use) -> bool {
    if used == Use::Returned {
        return true;
    }
    let returns = returns(ast, function.definition.node);
    if used == Use::Discarded {
        return returns.is_empty();
    }
    let [only] = returns.as_slice() else {
        return false;
    };
    let gives_a_value = matches!(
        ast.kind(*only),
        NodeKind::Stmt(Stmt::Return { value: Some(_) })
    );
    gives_a_value && last_statement(ast, function.body).map(|last| last.0) == Some(only.0)
}

fn last_statement(ast: &Ast, body: &[NodeId]) -> Option<NodeId> {
    let last = *body.last()?;
    let NodeKind::Stmt(Stmt::Try { body, handlers, .. } | Stmt::TryStar { body, handlers, .. }) =
        ast.kind(last)
    else {
        return Some(last);
    };
    let raises = |handler: &NodeId| {
        let end = ast.children(*handler).last();
        end.is_some_and(|end| matches!(ast.kind(end), NodeKind::Stmt(Stmt::Raise { .. })))
    };
    if ast.list(*handlers).iter().all(raises) {
        return ast.list(*body).last().copied();
    }
    None
}

fn fits(child: &Helper<'_>, used: Use) -> bool {
    let ast = child.function.file.ast;
    let pair = [child.caller.definition.node, child.function.definition.node];
    let Some(statement) = ast.enclosing_statement(child.call) else {
        return false;
    };
    let replaced = text_lines(ast, ast.range(statement));
    let bound = bound_parameters(child.function, child.call);
    let added = bound.len();
    let [outer_names, mut inner_names] = pair.map(|function| local_names(ast, function));
    inner_names.extend(bound);
    let both = |measure: fn(&Ast, NodeId) -> usize| -> usize {
        pair.iter().map(|function| measure(ast, *function)).sum()
    };
    let is_discarded = used == Use::Discarded;
    let given = pair.iter().map(|function| returns(ast, *function).len());
    pair.iter()
        .all(|function| too_deep(ast, *function).is_empty())
        && both(body_lines) + added - replaced <= MAX_LINES
        && outer_names.len() + inner_names.len() <= MAX_LOCALS
        && both(statements) + added - usize::from(is_discarded) <= MAX_STATEMENTS
        && both(branches) <= MAX_BRANCHES
        && given.sum::<usize>() - usize::from(!is_discarded) <= MAX_RETURNS
        && both(cyclomatic_complexity) - 1 <= MAX_COMPLEXITY
}
