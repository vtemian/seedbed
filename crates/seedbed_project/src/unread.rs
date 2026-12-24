use std::collections::HashSet;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::Ast;

use crate::discover::SourceFile;
use crate::facts::decorator_name;
use crate::index::UnreadKind;
use crate::role::Role;

const STAR: &str = "*";
const FUTURE: &str = "__future__";
const RUNNER_FUNCTIONS: &[&str] = &[
    "setup_module",
    "teardown_module",
    "setup_function",
    "teardown_function",
];
const RUNNER_METHODS: &[&str] = &[
    "setup_class",
    "teardown_class",
    "setup_method",
    "teardown_method",
];

pub(crate) struct UnreadFact {
    pub(crate) name: String,
    pub(crate) kind: UnreadKind,
    pub(crate) node: NodeId,
}

struct Binder<'file> {
    ast: &'file Ast,
    read: &'file HashSet<String>,
    is_test: bool,
    is_package: bool,
    found: Vec<UnreadFact>,
}

pub(crate) fn names_unread(
    file: &SourceFile,
    ast: &Ast,
    read: &HashSet<String>,
) -> Vec<UnreadFact> {
    let mut binder = Binder {
        ast,
        read,
        is_test: file.role == Role::Test || is_test_path(&file.path),
        is_package: file_name(&file.path) == "__init__.py",
        found: Vec::new(),
    };
    for node in ast.nodes() {
        binder.node(node);
    }
    binder.found
}

impl Binder<'_> {
    fn node(&mut self, node: NodeId) {
        let ast = self.ast;
        let kind = ast.kind(node);
        if let NodeKind::Stmt(statement) = kind {
            self.statement(node, statement);
        } else if let NodeKind::Arg(argument) = kind {
            self.variable(node, argument.arg);
        } else if let NodeKind::Expr(Expr::Name {
            id,
            ctx: ExprContext::Store,
        }) = kind
        {
            self.variable(node, *id);
        } else if let NodeKind::Expr(Expr::Attribute {
            attr,
            ctx: ExprContext::Store,
            ..
        }) = kind
        {
            self.add(node, UnreadKind::Attribute, &ast.identifier(*attr));
        }
    }

    fn statement(&mut self, node: NodeId, statement: &Stmt) {
        let ast = self.ast;
        if let Stmt::Import { names } = statement {
            self.imports(*names);
        } else if let Stmt::ImportFrom { module, names, .. } = statement {
            if module.is_none_or(|module| ast.identifier(module) != FUTURE) {
                self.imports(*names);
            }
        } else if let Stmt::ClassDef { name, .. } = statement {
            let name = ast.identifier(*name);
            if !(self.is_test && name.contains("Test")) {
                self.add(node, UnreadKind::Class, &name);
            }
        } else if let Stmt::FunctionDef {
            name,
            args,
            decorator_list,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name,
            args,
            decorator_list,
            ..
        } = statement
        {
            let kind = self.function_kind(*args, *decorator_list);
            let name = ast.identifier(*name);
            if !self.is_run(kind, &name) {
                self.add(node, kind, &name);
            }
        }
    }

    fn imports(&mut self, names: NodeList) {
        let ast = self.ast;
        if self.is_package {
            return;
        }
        for node in ast.list(names) {
            let NodeKind::Alias(alias) = ast.kind(*node) else {
                continue;
            };
            let name = ast.identifier(alias.asname.unwrap_or(alias.name));
            let name = name.split('.').next().unwrap_or_default();
            if name != STAR {
                self.add(*node, UnreadKind::Import, name);
            }
        }
    }

    fn function_kind(&self, arguments: NodeId, decorators: NodeList) -> UnreadKind {
        let ast = self.ast;
        let decorators = ast.list(decorators).iter();
        let decorators: Vec<String> = decorators
            .filter_map(|decorator| decorator_name(ast, *decorator))
            .collect();
        let has = |name: &str| decorators.iter().any(|decorator| decorator == name);
        if has("property") {
            return UnreadKind::Property;
        }
        if has("staticmethod") || has("classmethod") || self.takes_self(arguments) {
            return UnreadKind::Method;
        }
        UnreadKind::Function
    }

    fn takes_self(&self, arguments: NodeId) -> bool {
        let ast = self.ast;
        let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
            return false;
        };
        let first = ast.list(arguments.args).first();
        first.is_some_and(|first| {
            matches!(ast.kind(*first), NodeKind::Arg(first) if ast.identifier(first.arg) == "self")
        })
    }

    fn is_run(&self, kind: UnreadKind, name: &str) -> bool {
        match kind {
            UnreadKind::Function => {
                self.is_test && (name.starts_with("test_") || RUNNER_FUNCTIONS.contains(&name))
            }
            UnreadKind::Method => {
                let is_called = name.starts_with("test_") || RUNNER_METHODS.contains(&name);
                is_dunder(name) || (self.is_test && is_called)
            }
            UnreadKind::Attribute
            | UnreadKind::Class
            | UnreadKind::Import
            | UnreadKind::Property
            | UnreadKind::Variable => false,
        }
    }

    fn variable(&mut self, node: NodeId, name: TextRange) {
        let name = self.ast.identifier(name);
        let is_private = name.starts_with('_') && !name.starts_with("__");
        if is_private || is_dunder(&name) || ["self", "object"].contains(&name.as_ref()) {
            return;
        }
        self.add(node, UnreadKind::Variable, &name);
    }

    fn add(&mut self, node: NodeId, kind: UnreadKind, name: &str) {
        if !self.read.contains(name) {
            self.found.push(UnreadFact {
                name: name.to_owned(),
                kind,
                node,
            });
        }
    }
}

fn is_dunder(name: &str) -> bool {
    name.starts_with("__") && name.ends_with("__")
}

fn file_name(path: &str) -> &str {
    path.rsplit_once('/').map_or(path, |(_, name)| name)
}

fn is_test_path(path: &str) -> bool {
    let is_below = |folder: &str| path.starts_with(folder) || path.contains(&format!("/{folder}"));
    let Some(stem) = path.strip_suffix(".py") else {
        return is_below("test/") || is_below("tests/");
    };
    is_below("test") || stem.ends_with("_test") || stem.ends_with("-test")
}
