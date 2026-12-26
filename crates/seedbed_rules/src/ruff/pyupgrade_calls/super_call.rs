use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, ScopeId, ScopeKind, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values, resolved_names, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SUPER_CALL_WITH_PARAMETERS: Rule = Rule {
    name: "super-call-with-parameters",
    summary: "super() given the class and the first parameter it already knows",
    advice: "call super() with no arguments",
    origin: Origin::Ruff("UP008"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if is_redundant(file, site)
            && let Some(range) = arguments_range(site)
        {
            let message = "use `super()` instead of `super(__class__, self)`".to_owned();
            found.push_range(&file.place, range, message);
        }
    }
}

fn arguments_range(site: Site<'_>) -> Option<TextRange> {
    let call = call_arguments::call(site.ast, site.node)?;
    let func = site.ast.range(call.func);
    let tokens = site.ast.tokens();
    let start = tokens.partition_point(|token| token.range.start < func.end);
    let open = tokens
        .get(start..)?
        .iter()
        .find(|token| token.kind == TokenKind::Lpar)?;
    let whole = site.range(site.node);
    let written = site.range(call.func);
    if written.end >= whole.end {
        return Some(whole);
    }
    Some(TextRange {
        start: written.end + (open.range.start - func.end),
        end: whole.end,
    })
}

fn is_redundant(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let ast = site.ast;
    let Some(call) = call_arguments::call(ast, site.node) else {
        return false;
    };
    let [first, second] = call.args else {
        return false;
    };
    let NodeKind::Expr(Expr::Name { id: second, .. }) = ast.kind(*second) else {
        return false;
    };
    let Some(scope) = running_scope(file, site) else {
        return false;
    };
    let kind = file.semantic.scope(scope).kind;
    if !matches!(kind, ScopeKind::Function | ScopeKind::Lambda)
        || !resolved_names::is_builtin_named(file, site.place(call.func), "super")
    {
        return false;
    }
    let Some(callable) = Callable::of(file, site, scope) else {
        return false;
    };
    let sees_the_class =
        !is_explicit(file, site, call.func) || callable.reads_class_cell(file, site);
    ast.identifier(*second) == callable.parameter
        && sees_the_class
        && names_the_class(file, site, (scope, *first))
}

fn running_scope(file: &FileContext<'_>, site: Site<'_>) -> Option<ScopeId> {
    let semantic = file.semantic;
    let mut scope = semantic.scope_of(site.place(site.node))?;
    while matches!(
        semantic.scope(scope).kind,
        ScopeKind::Annotation
            | ScopeKind::TypeAlias
            | ScopeKind::TypeVariable
            | ScopeKind::TypeParameters
    ) {
        scope = semantic.scope(scope).parent?;
    }
    Some(scope)
}

fn written_node(file: &FileContext<'_>, site: Site<'_>) -> NodeId {
    let mut place = site.place(site.node);
    while let Some(quoted) = place.quoted {
        place = file.semantic.quoted_annotation(quoted).place;
    }
    place.node
}

struct Callable<'file> {
    scope: ScopeId,
    parameter: String,
    tree: &'file Ast,
    searched: NodeId,
}

impl<'file> Callable<'file> {
    fn of(file: &FileContext<'file>, site: Site<'_>, scope: ScopeId) -> Option<Self> {
        let owner = file.semantic.scope(scope).place;
        let mut tree = file.semantic.tree(file.ast, owner);
        let (arguments, searched) =
            if let NodeKind::Expr(Expr::Lambda { args, body }) = tree.kind(owner.node) {
                (*args, *body)
            } else {
                tree = file.ast;
                let function = enclosing_function(tree, written_node(file, site))?;
                (arguments_of(tree, function)?, function)
            };
        let NodeKind::Arguments(arguments) = tree.kind(arguments) else {
            return None;
        };
        let first = *tree.list(arguments.args).first()?;
        let NodeKind::Arg(first) = tree.kind(first) else {
            return None;
        };
        Some(Self {
            scope,
            parameter: tree.identifier(first.arg).into_owned(),
            tree,
            searched,
        })
    }

    fn reads_class_cell(&self, file: &FileContext<'_>, site: Site<'_>) -> bool {
        if binds(file, site, (self.scope, "__class__")) {
            return false;
        }
        let ast = self.tree;
        let mut waiting = vec![self.searched];
        while let Some(node) = waiting.pop() {
            if let NodeKind::Expr(Expr::Name {
                id,
                ctx: ExprContext::Load,
            }) = ast.kind(node)
                && matches!(&*ast.identifier(*id), "super" | "__class__")
            {
                return true;
            }
            if !matches!(ast.kind(node), NodeKind::Stmt(Stmt::ClassDef { .. })) {
                waiting.extend(ast.children(node));
            }
        }
        false
    }
}

fn enclosing_function(ast: &Ast, node: NodeId) -> Option<NodeId> {
    std::iter::successors(Some(node), |node| ast.parent(*node))
        .find(|node| arguments_of(ast, *node).is_some())
}

fn arguments_of(ast: &Ast, function: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        ast.kind(function)
    else {
        return None;
    };
    Some(*args)
}

fn is_explicit(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    let implicit = matches!(site.ast.kind(func), NodeKind::Expr(Expr::Name { .. }))
        && seen_name::reached(file, site.place(func), site.place(func)) == Some(Target::Builtin);
    !implicit
}

fn binds(file: &FileContext<'_>, site: Site<'_>, (scope, name): (ScopeId, &str)) -> bool {
    let semantic = file.semantic;
    let start = site.range(site.node).start;
    semantic.symbol_named(scope, name).is_some_and(|symbol| {
        semantic
            .symbol(symbol)
            .bindings
            .iter()
            .any(|binding| semantic.binding(*binding).range.start < start)
    })
}

fn names_the_class(
    file: &FileContext<'_>,
    site: Site<'_>,
    (scope, first): (ScopeId, NodeId),
) -> bool {
    let semantic = file.semantic;
    let mut classes = std::iter::successors(Some(scope), |id| semantic.scope(*id).parent)
        .map(|id| semantic.scope(id))
        .filter(|scope| scope.kind == ScopeKind::Class)
        .map(|scope| scope.place);
    let Some(class) = classes.next() else {
        return false;
    };
    let Some(path) = dotted(site.ast, first) else {
        return false;
    };
    if let [name] = path.as_slice() {
        if binds(file, site, (scope, name)) {
            return false;
        }
        if name != "__class__" {
            let is_own = class_name(file.ast, class).is_some_and(|own| own == *name);
            if !is_own || classes.next().is_some() {
                return false;
            }
        }
    } else {
        let mut enclosing = std::iter::once(class).chain(classes);
        let matches = path.iter().rev().all(|name| {
            enclosing
                .next()
                .and_then(|class| class_name(file.ast, class))
                .is_some_and(|own| own == *name)
        });
        if !matches || enclosing.next().is_some() {
            return false;
        }
    }
    !is_slotted_dataclass(file, class)
}

fn dotted(ast: &Ast, node: NodeId) -> Option<Vec<String>> {
    let mut path = Vec::new();
    let mut current = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(current) {
        path.push(ast.identifier(*attr).into_owned());
        current = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(current) else {
        return None;
    };
    path.push(ast.identifier(*id).into_owned());
    path.reverse();
    Some(path)
}

fn class_name(ast: &Ast, class: Place) -> Option<String> {
    let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = ast.kind(class.node) else {
        return None;
    };
    Some(ast.identifier(*name).into_owned())
}

fn is_slotted_dataclass(file: &FileContext<'_>, class: Place) -> bool {
    let ast = file.ast;
    let NodeKind::Stmt(Stmt::ClassDef { decorator_list, .. }) = ast.kind(class.node) else {
        return false;
    };
    ast.list(*decorator_list).iter().any(|decorator| {
        call_arguments::call(ast, *decorator).is_some_and(|call| {
            call.keyword("slots")
                .is_some_and(|(_, value)| constant_values::is_true(ast, value))
                && seen_name::qualified_name(file, Place::file(call.func))
                    .is_some_and(|name| name.is("dataclasses.dataclass"))
        })
    })
}
