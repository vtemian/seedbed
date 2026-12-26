mod calls;
mod spoken;

use std::collections::HashMap;
use std::slice::from_ref;

use seedbed_project::{DefinitionKind, FileId, Role};
use seedbed_python::{Expr, Mod, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::Place;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};

use calls::Calls;

const FEATURES: &str = "features";
const TABLE: &str = "ROUTES";

const VIEWS_ONLY: &str = "views.py holds only imports and the functions routes.py names";
const ROUTES_ONLY: &str = "routes.py holds only imports and route registration";
const NO_FUNCTION: &str = "schemas.py holds no function";
const CONSTANTS_ONLY: &str = "messages.py holds only constant assignments";
const LITERAL: &str = "a message in views.py is a name from messages.py, not a literal";

pub(crate) const ROUTE_MODULES: Rule = Rule {
    name: "route-modules",
    summary: "a module of a feature that holds something other than what its name says",
    advice: "routes.py registers, views.py implements the registered functions, schemas.py holds models, messages.py holds texts, a domain module holds the rest",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::Project(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Routes,
    Views,
    Schemas,
    Messages,
}

struct Module<'project, 'run> {
    id: FileId,
    file: &'project FileContext<'run>,
}

impl Module<'_, '_> {
    fn body(&self) -> &[NodeId] {
        let ast = self.file.ast;
        let NodeKind::Mod(Mod::Module { body, .. }) = ast.kind(ast.root()) else {
            return &[];
        };
        ast.list(*body)
    }

    fn report(&self, node: NodeId, message: &str, found: &mut ProjectDiagnostics) {
        let ast = self.file.ast;
        let around = ast
            .dotted_name(node)
            .or_else(|| ast.enclosing_dotted_name(node));
        match around {
            Some(name) => found.push_named(self.file, node, &name, message.to_owned()),
            None => found.push(self.file, node, message.to_owned()),
        }
    }
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let files = project.index.files().zip(&project.files);
    let parts: Vec<(Part, Module<'_, '_>)> = files
        .filter_map(|((id, _), file)| Some((part_of(file.place.path)?, Module { id, file })))
        .collect();
    if parts.is_empty() {
        return;
    }
    let calls = Calls::new(project);
    let views = Views::new(project, &parts);
    for (part, module) in &parts {
        match part {
            Part::Routes => check_routes(module, &calls, found),
            Part::Views => {
                check_views(module, &views, found);
                for message in spoken::literals(module, &calls) {
                    module.report(message, LITERAL, found);
                }
            }
            Part::Schemas => check_schemas(module, found),
            Part::Messages => check_messages(module, found),
        }
    }
}

fn part_of(path: &str) -> Option<Part> {
    let mut segments = path.rsplit('/');
    let name = segments.next()?;
    if segments.nth(1) != Some(FEATURES) {
        return None;
    }
    match name {
        "routes.py" => Some(Part::Routes),
        "views.py" => Some(Part::Views),
        "schemas.py" => Some(Part::Schemas),
        "messages.py" => Some(Part::Messages),
        _ => None,
    }
}

struct Views<'project> {
    project: &'project ProjectContext<'project>,
    routes: HashMap<&'project str, FileId>,
    functions: HashMap<(FileId, u32), &'project str>,
}

impl<'project> Views<'project> {
    fn new(project: &'project ProjectContext<'_>, parts: &[(Part, Module<'project, '_>)]) -> Self {
        let routes = parts.iter().filter(|(part, _)| *part == Part::Routes);
        let routes = routes.map(|(_, module)| (folder(module.file.place.path), module.id));
        let functions = project.index.definitions();
        let functions = functions.filter(|(_, one)| one.kind == DefinitionKind::Function);
        Self {
            project,
            routes: routes.collect(),
            functions: functions
                .map(|(_, one)| ((one.file, one.node.0), one.name.as_str()))
                .collect(),
        }
    }

    fn is_routed(&self, module: &Module<'_, '_>, statement: NodeId) -> bool {
        let routes = self.routes.get(folder(module.file.place.path));
        let name = self.functions.get(&(module.id, statement.0));
        let (Some(routes), Some(name)) = (routes, name) else {
            return false;
        };
        let index = self.project.index;
        index
            .value_sites(name)
            .iter()
            .any(|one| one.file == *routes)
            || index.calls(name).iter().any(|one| one.file == *routes)
    }
}

fn folder(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(folder, _)| folder)
}

fn check_views(module: &Module<'_, '_>, views: &Views<'_>, found: &mut ProjectDiagnostics) {
    for statement in module.body() {
        if !is_import(module.file, *statement) && !views.is_routed(module, *statement) {
            module.report(*statement, VIEWS_ONLY, found);
        }
    }
}

fn check_routes(module: &Module<'_, '_>, calls: &Calls, found: &mut ProjectDiagnostics) {
    for statement in module.body() {
        if is_import(module.file, *statement) {
            continue;
        }
        if !is_registration(module, calls, *statement) {
            module.report(*statement, ROUTES_ONLY, found);
            continue;
        }
        for foreign in foreign_parts(module.file.ast, *statement) {
            module.report(foreign, ROUTES_ONLY, found);
        }
    }
}

fn is_registration(module: &Module<'_, '_>, calls: &Calls, statement: NodeId) -> bool {
    let ast = module.file.ast;
    if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) {
        return calls.registrations.contains(&(module.id, value.0));
    }
    let Some((names, value)) = assignment(ast, statement) else {
        return false;
    };
    if calls.routers.contains(&(module.id, value.0)) {
        return true;
    }
    let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = ast.kind(value) else {
        return false;
    };
    let mut rows = ast.list(*elts).iter();
    names == [TABLE] && rows.all(|row| calls.routes.contains(&(module.id, row.0)))
}

fn foreign_parts(ast: &Ast, statement: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![statement];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if matches!(
            kind,
            NodeKind::Expr(Expr::Lambda { .. } | Expr::NamedExpr { .. })
        ) {
            found.push(node);
            continue;
        }
        waiting.extend(ast.children(node));
    }
    found
}

fn check_schemas(module: &Module<'_, '_>, found: &mut ProjectDiagnostics) {
    let ast = module.file.ast;
    for function in ast.functions() {
        if ast.enclosing_dotted_name(function).is_none() {
            module.report(function, NO_FUNCTION, found);
        }
    }
    let statements = module.body().iter().chain(class_bodies(ast));
    for statement in statements {
        let Some((_, value)) = bound(ast, *statement) else {
            continue;
        };
        for lambda in bound_lambdas(ast, value) {
            module.report(lambda, NO_FUNCTION, found);
        }
    }
}

fn class_bodies(ast: &Ast) -> impl Iterator<Item = &NodeId> {
    let classes = ast
        .nodes()
        .filter(|node| ast.enclosing_function(*node).is_none());
    classes.flat_map(|node| match ast.kind(node) {
        NodeKind::Stmt(Stmt::ClassDef { body, .. }) => ast.list(*body),
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_)
        | NodeKind::Comprehension(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_) => &[],
    })
}

fn bound_lambdas(ast: &Ast, value: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        if is_lambda(ast, node) {
            found.push(node);
        } else if passes_value(ast, node) {
            waiting.extend(ast.children(node));
        }
    }
    found
}

fn passes_value(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::List { .. }
                | Expr::Tuple { .. }
                | Expr::Set { .. }
                | Expr::Dict { .. }
                | Expr::Starred { .. }
                | Expr::IfExp { .. }
                | Expr::BoolOp { .. }
                | Expr::NamedExpr { .. }
        )
    )
}

fn holds_lambda(ast: &Ast, value: NodeId) -> bool {
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        if is_lambda(ast, node) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn check_messages(module: &Module<'_, '_>, found: &mut ProjectDiagnostics) {
    let ast = module.file.ast;
    for statement in module.body() {
        let is_constant = assignment(ast, *statement).is_some_and(|(names, value)| {
            names.iter().all(|name| is_constant_name(name)) && !holds_lambda(ast, value)
        });
        if !is_constant && !is_import(module.file, *statement) {
            module.report(*statement, CONSTANTS_ONLY, found);
        }
    }
}

fn is_constant_name(name: &str) -> bool {
    name.contains(char::is_uppercase) && !name.contains(char::is_lowercase)
}

fn is_lambda(ast: &Ast, value: NodeId) -> bool {
    matches!(ast.kind(value), NodeKind::Expr(Expr::Lambda { .. }))
}

fn assignment(ast: &Ast, statement: NodeId) -> Option<(Vec<&str>, NodeId)> {
    let (targets, value) = bound(ast, statement)?;
    let names: Option<Vec<&str>> = targets.iter().map(|name| name_text(ast, *name)).collect();
    Some((names?, value))
}

fn bound(ast: &Ast, statement: NodeId) -> Option<(&[NodeId], NodeId)> {
    let NodeKind::Stmt(statement) = ast.kind(statement) else {
        return None;
    };
    let (targets, value) = if let Stmt::Assign { targets, value, .. } = statement {
        (ast.list(*targets), *value)
    } else if let Stmt::AnnAssign { target, value, .. } = statement {
        (from_ref(target), (*value)?)
    } else {
        return None;
    };
    Some((targets, value))
}

fn name_text(ast: &Ast, target: NodeId) -> Option<&str> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return None;
    };
    Some(ast.text(*id))
}

fn is_import(file: &FileContext<'_>, statement: NodeId) -> bool {
    let ast = file.ast;
    let is_plain = |node: NodeId| {
        matches!(
            ast.kind(node),
            NodeKind::Stmt(Stmt::Import { .. } | Stmt::ImportFrom { .. })
        )
    };
    if let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(statement) {
        let name = file.semantic.qualified_name(ast, Place::file(*test));
        return name.is_some_and(|name| name.is("typing.TYPE_CHECKING"))
            && ast.list(*orelse).is_empty()
            && ast.list(*body).iter().all(|node| is_plain(*node));
    }
    is_plain(statement)
}
