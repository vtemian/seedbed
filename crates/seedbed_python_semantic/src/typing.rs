use std::collections::HashSet;
use std::ops::Range;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant};

use crate::Semantic;
use crate::binding::BindingKind;
use crate::id::NameId;
use crate::import::Import;
use crate::reference::{Reference, ReferenceKind, Resolution};
use crate::scope::Place;
use crate::walk::{Context, Walker};

const MODULES: &[&str] = &["typing", "typing_extensions", "annotationlib"];

const FUNCTIONS: &[TypeTaker] = &[
    TypeTaker {
        name: "cast",
        positions: 0..1,
        keywords: &["typ"],
    },
    TypeTaker {
        name: "ForwardRef",
        positions: 0..1,
        keywords: &["arg"],
    },
    TypeTaker {
        name: "NewType",
        positions: 1..2,
        keywords: &["tp"],
    },
    TypeTaker {
        name: "TypeAliasType",
        positions: 1..2,
        keywords: &["value"],
    },
    TypeTaker {
        name: "TypeVar",
        positions: 1..usize::MAX,
        keywords: &["bound", "default"],
    },
    TypeTaker {
        name: "ParamSpec",
        positions: 0..0,
        keywords: &["bound", "default"],
    },
    TypeTaker {
        name: "TypeVarTuple",
        positions: 0..0,
        keywords: &["default"],
    },
];

struct TypeTaker {
    name: &'static str,
    positions: Range<usize>,
    keywords: &'static [&'static str],
}

#[derive(Default)]
pub(crate) struct TypeArguments {
    nodes: HashSet<u32>,
}

impl TypeArguments {
    pub(crate) fn of(model: &Semantic, ast: &Ast) -> Self {
        let mut found = Self::default();
        let names = typing_names(model);
        let has_star = has_typing_star(model);
        if names.is_empty() && !has_star {
            return found;
        }
        for reference in &model.references {
            let is_star = has_star && reference.resolution == Resolution::StarImport;
            if reference.kind != ReferenceKind::Load
                || reference.place.quoted.is_some()
                || !(is_star || names.contains(&reference.name))
            {
                continue;
            }
            if let Some(call) = call_of(ast, reference.place.node)
                && let Some(taker) = taker(model, ast, reference, call.function)
            {
                found.nodes.extend(taker.types_in(ast, call.node));
            }
        }
        found
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    fn contains(&self, node: NodeId) -> bool {
        self.nodes.contains(&node.0)
    }
}

impl TypeTaker {
    fn types_in(&self, ast: &Ast, call: NodeId) -> Vec<u32> {
        let mut found = Vec::new();
        let mut counted = true;
        for (at, child) in ast.children(call).enumerate() {
            counted = counted && !matches!(ast.kind(child), NodeKind::Expr(Expr::Starred { .. }));
            let takes_type = if let NodeKind::Keyword(keyword) = ast.kind(child) {
                let name = keyword.arg.map(|name| ast.identifier(name));
                name.is_some_and(|name| self.keywords.contains(&name.as_ref()))
            } else {
                counted && at > 0 && self.positions.contains(&(at - 1))
            };
            if takes_type && holds_text(ast, child) {
                found.push(child.0);
            }
        }
        found
    }
}

struct TypingCall {
    node: NodeId,
    function: NodeId,
}

pub(crate) fn call(walker: &mut Walker<'_>, node: NodeId, context: Context) {
    let is_in_file = walker.place(node).quoted.is_none();
    for child in walker.ast.children(node) {
        let takes_type = is_in_file && walker.types.contains(child);
        walker.visit(child, context.names_types(takes_type));
    }
}

fn typing_names(model: &Semantic) -> HashSet<NameId> {
    let bindings = model.bindings.iter().filter(|binding| {
        let BindingKind::Import(id) = binding.kind else {
            return false;
        };
        match model.import(id) {
            Import::Module { path, .. } => {
                MODULES.contains(&path.split('.').next().unwrap_or_default())
            }
            Import::Member { level, module, .. } => {
                *level == 0
                    && module
                        .as_deref()
                        .is_some_and(|name| MODULES.contains(&name))
            }
        }
    });
    bindings.map(|binding| binding.name).collect()
}

fn has_typing_star(model: &Semantic) -> bool {
    model.stars.iter().any(|star| {
        let module = star.module.as_deref();
        star.level == 0 && module.is_some_and(|module| MODULES.contains(&module))
    })
}

fn call_of(ast: &Ast, name: NodeId) -> Option<TypingCall> {
    let mut function = name;
    let mut node = ast.parent(function)?;
    if matches!(ast.kind(node), NodeKind::Expr(Expr::Attribute { .. })) {
        function = node;
        node = ast.parent(function)?;
    }
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
        return None;
    };
    (func.0 == function.0).then_some(TypingCall { node, function })
}

fn taker(
    model: &Semantic,
    ast: &Ast,
    reference: &Reference,
    function: NodeId,
) -> Option<&'static TypeTaker> {
    if reference.resolution == Resolution::StarImport {
        let is_name = function.0 == reference.place.node.0;
        return named(model.name(reference.name)).filter(|_| is_name);
    }
    let names = model.qualified_names(ast, Place::file(function));
    names.iter().find_map(|name| {
        let (module, function) = name.path.split_once('.')?;
        let is_typing = MODULES.contains(&module) && name.is(&name.path);
        named(function).filter(|_| is_typing)
    })
}

fn named(function: &str) -> Option<&'static TypeTaker> {
    FUNCTIONS.iter().find(|taker| taker.name == function)
}

fn holds_text(ast: &Ast, argument: NodeId) -> bool {
    let mut waiting = vec![argument];
    while let Some(node) = waiting.pop() {
        if matches!(ast.constant(node), Some(Constant::Text(_))) {
            return true;
        }
        if !matches!(ast.kind(node), NodeKind::Expr(Expr::Call { .. })) {
            waiting.extend(ast.children(node));
        }
    }
    false
}
