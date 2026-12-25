use std::collections::HashSet;
use std::ops::Range;

use seedbed_python::{Expr, NodeId, NodeKind, TextRange};
use seedbed_python_ast::{Ast, Constant};

use crate::binding::BindingKind;
use crate::generics;
use crate::id::NameId;
use crate::import::Import;
use crate::reference::{Reference, ReferenceKind, Resolution};
use crate::scope::Place;
use crate::walk::{Context, Walker};
use crate::{Annotations, Semantic};

const MODULES: &[&str] = &["typing", "typing_extensions", "annotationlib"];
const MYPY: &str = "mypy_extensions";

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
        keywords: &["value", "type_params"],
    },
    TypeTaker {
        name: "TypeForm",
        positions: 0..1,
        keywords: &[],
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
    TypeTaker {
        name: "NamedTuple",
        positions: 0..0,
        keywords: &[],
    },
    TypeTaker {
        name: "TypedDict",
        positions: 0..0,
        keywords: &["extra_items"],
    },
];

const ARGUMENTS: &[&str] = &[
    "Arg",
    "DefaultArg",
    "NamedArg",
    "DefaultNamedArg",
    "VarArg",
    "KwArg",
];

const ARGUMENT: TypeTaker = TypeTaker {
    name: "Arg",
    positions: 0..1,
    keywords: &["type"],
};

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
    pub(crate) fn of(model: &Semantic, ast: &Ast, annotations: Annotations) -> Self {
        let mut found = Self::default();
        found.nodes.extend(generics::types(model, ast));
        let legacy = annotations == Annotations::Evaluated;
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
                found.nodes.extend(taker.types_in(ast, call.node, legacy));
            }
        }
        found
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub(crate) fn contains(&self, node: NodeId) -> bool {
        self.nodes.contains(&node.0)
    }
}

impl TypeTaker {
    fn types_in(&self, ast: &Ast, call: NodeId, legacy: bool) -> Vec<u32> {
        match self.name {
            "NamedTuple" => return field_types(ast, call),
            "TypedDict" => {
                return mapping_types(self, ast, call, legacy && may_name_fields(ast, call));
            }
            _ => {}
        }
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

fn may_name_fields(ast: &Ast, call: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { args, .. }) = ast.kind(call) else {
        return false;
    };
    match ast.list(*args) {
        [_] => true,
        [_, fields] => matches!(ast.constant(*fields), Some(Constant::None)),
        _ => false,
    }
}

fn mapping_types(taker: &TypeTaker, ast: &Ast, call: NodeId, legacy: bool) -> Vec<u32> {
    let mut found = Vec::new();
    for (at, child) in ast.children(call).enumerate().skip(1) {
        if let NodeKind::Keyword(keyword) = ast.kind(child) {
            let is_field = legacy
                && keyword
                    .arg
                    .is_some_and(|name| ast.identifier(name) != "total");
            if is_field || is_typed(taker, ast, keyword.arg) {
                found.push(child);
            }
        } else if let NodeKind::Expr(Expr::Dict { values, .. }) = ast.kind(child)
            && at > 1
        {
            found.extend_from_slice(ast.list(*values));
        }
    }
    holding_text(ast, found)
}

fn is_typed(taker: &TypeTaker, ast: &Ast, name: Option<TextRange>) -> bool {
    name.is_none_or(|name| taker.keywords.contains(&ast.identifier(name).as_ref()))
}

fn field_types(ast: &Ast, call: NodeId) -> Vec<u32> {
    let mut found = Vec::new();
    for (at, child) in ast.children(call).enumerate().skip(1) {
        if let NodeKind::Keyword(keyword) = ast.kind(child) {
            found.extend(keyword_types(ast, keyword.arg, keyword.value));
        } else if at > 1 {
            found.extend(pair_types(ast, child));
        }
    }
    holding_text(ast, found)
}

fn keyword_types(ast: &Ast, name: Option<TextRange>, value: NodeId) -> Vec<NodeId> {
    if name.is_some() {
        return vec![value];
    }
    if let NodeKind::Expr(Expr::Dict { values, .. }) = ast.kind(value) {
        return ast.list(*values).to_vec();
    }
    Vec::new()
}

fn pair_types(ast: &Ast, fields: NodeId) -> Vec<NodeId> {
    items(ast, fields)
        .iter()
        .filter_map(|field| match items(ast, *field) {
            [_, annotation] => Some(*annotation),
            _ => None,
        })
        .collect()
}

fn items(ast: &Ast, node: NodeId) -> &[NodeId] {
    if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = ast.kind(node) {
        return ast.list(*elts);
    }
    &[]
}

fn holding_text(ast: &Ast, nodes: Vec<NodeId>) -> Vec<u32> {
    nodes
        .into_iter()
        .filter(|node| holds_text(ast, *node))
        .map(|node| node.0)
        .collect()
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

fn is_typing_module(module: &str) -> bool {
    module == MYPY || MODULES.contains(&module)
}

fn typing_names(model: &Semantic) -> HashSet<NameId> {
    let bindings = model.bindings.iter().filter(|binding| {
        let BindingKind::Import(id) = binding.kind else {
            return false;
        };
        match model.import(id) {
            Import::Module { path, .. } => {
                is_typing_module(path.split('.').next().unwrap_or_default())
            }
            Import::Member { level, module, .. } => {
                *level == 0 && module.as_deref().is_some_and(is_typing_module)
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
        if !name.is(&name.path) {
            return None;
        }
        if module == MYPY {
            return ARGUMENTS.contains(&function).then_some(&ARGUMENT);
        }
        named(function).filter(|_| MODULES.contains(&module))
    })
}

fn named(function: &str) -> Option<&'static TypeTaker> {
    FUNCTIONS.iter().find(|taker| taker.name == function)
}

pub(crate) fn holds_text(ast: &Ast, argument: NodeId) -> bool {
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
