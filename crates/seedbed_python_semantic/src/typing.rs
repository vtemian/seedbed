use std::collections::{HashMap, HashSet};
use std::ops::Range;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::binding::BindingKind;
use crate::dialect::Dialect;
use crate::generics;
use crate::id::{NameId, QuotedId};
use crate::import::Import;
use crate::latest::Tree;
use crate::reference::ReferenceKind;
use crate::scope::Place;
use crate::{Semantic, typed_dict};

const MODULES: &[&str] = &["typing", "typing_extensions", "_typeshed"];
const MYPY: &str = "mypy_extensions";
const ANNOTATIONS: &str = "annotationlib";

const FUNCTIONS: &[TypeTaker] = &[
    TypeTaker {
        name: "cast",
        positions: 0..1,
        keywords: &["typ"],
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

const FORWARD: &[TypeTaker] = &[
    TypeTaker {
        name: "ForwardRef",
        positions: 0..1,
        keywords: &["arg"],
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

pub(crate) struct TypeTaker {
    name: &'static str,
    positions: Range<usize>,
    keywords: &'static [&'static str],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Reading {
    Type,
    Value,
    Literal,
    AsAround,
}

type Spot = (Option<QuotedId>, u32);

#[derive(Default)]
pub(crate) struct Readings<'model> {
    model: Option<&'model Semantic>,
    nodes: HashMap<Spot, Reading>,
    quoted: HashMap<Spot, QuotedId>,
    differs: bool,
}

impl<'model> Readings<'model> {
    pub(crate) fn of(model: &'model Semantic, ast: &Ast) -> Self {
        let mut found = Self {
            model: Some(model),
            ..Self::default()
        };
        let file = Tree {
            model,
            ast,
            quoted: None,
            unread: None,
        };
        generics::read(file, &mut found);
        for (id, quoted) in model.quoted() {
            found.quoted.insert(spot(quoted.place), id);
            let tree = Tree {
                ast: quoted.annotation.ast(),
                quoted: Some(id),
                ..file
            };
            generics::read(tree, &mut found);
        }
        typed_dict::read_extra_items(file, &mut found);
        found.read_aliases(file);
        found.read_calls(file);
        found
    }

    pub(crate) fn of_unread(&self, text: Place, ast: &Ast) -> Option<Self> {
        let model = self.model?;
        let tree = Tree {
            model,
            ast,
            quoted: None,
            unread: Some(text),
        };
        let mut found = Self {
            model: Some(model),
            ..Self::default()
        };
        generics::read(tree, &mut found);
        for call in ast.of_kind(NodeType::Call) {
            if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(call) {
                found.read_call(tree, (call, *func));
            }
        }
        Some(found)
    }

    pub(crate) fn differs(&self) -> bool {
        self.differs
    }

    pub(crate) fn get(&self, place: Place) -> Option<Reading> {
        self.nodes.get(&spot(place)).copied()
    }

    pub(crate) fn quoted_at(&self, place: Place) -> Option<QuotedId> {
        self.quoted.get(&spot(place)).copied()
    }

    pub(crate) fn add(&mut self, tree: Tree<'_>, node: NodeId, reading: Reading) {
        if tree.unread.is_none() {
            let (was_type, was_literal) = (tree.is_type(node), tree.is_literal(node));
            self.differs |= match reading {
                Reading::Type => !was_type || was_literal,
                Reading::Value => was_type,
                Reading::Literal => was_type && !was_literal,
                Reading::AsAround => true,
            };
        }
        self.nodes.insert(spot(tree.place(node)), reading);
    }

    fn read_aliases(&mut self, tree: Tree<'_>) {
        for statement in tree.ast.of_kind(NodeType::AnnAssign) {
            if let NodeKind::Stmt(Stmt::AnnAssign {
                annotation,
                value: Some(value),
                ..
            }) = tree.ast.kind(statement)
                && is_alias(tree, *annotation)
            {
                self.add(tree, *value, Reading::Type);
            }
        }
    }

    fn read_calls(&mut self, file: Tree<'_>) {
        let model = file.model;
        let names = typing_names(model);
        if names.is_empty() {
            return;
        }
        for reference in &model.references {
            if reference.kind != ReferenceKind::Load || !names.contains(&reference.name) {
                continue;
            }
            let tree = Tree {
                ast: model.tree(file.ast, reference.place),
                quoted: reference.place.quoted,
                ..file
            };
            if let Some(call) = call_of(tree.ast, reference.place.node) {
                self.read_call(tree, call);
            }
        }
    }

    fn read_call(&mut self, tree: Tree<'_>, (call, function): (NodeId, NodeId)) {
        if let Some(taker) = taker(tree, function) {
            for node in taker.types_in(tree.ast, call, tree.model.dialect) {
                self.add(tree, node, Reading::Type);
            }
        }
    }
}

fn spot(place: Place) -> Spot {
    (place.quoted, place.node.0)
}

fn is_alias(tree: Tree<'_>, annotation: NodeId) -> bool {
    tree.name(annotation).is_some_and(|name| {
        let found = name.path.split_once('.');
        found.is_some_and(|(module, member)| MODULES.contains(&module) && member == "TypeAlias")
            && name.is(&name.path)
    })
}

impl TypeTaker {
    pub(crate) fn types_in(&self, ast: &Ast, call: NodeId, dialect: Dialect) -> Vec<NodeId> {
        match self.name {
            "NamedTuple" => return field_types(ast, call),
            "TypedDict" => {
                let has_keywords = dialect.has_typed_dict_keywords() && may_name_fields(ast, call);
                return mapping_types(self, ast, call, has_keywords);
            }
            _ => {}
        }
        let mut found = Vec::new();
        for (at, child) in ast.children(call).enumerate() {
            let takes_type = if let NodeKind::Keyword(keyword) = ast.kind(child) {
                let name = keyword.arg.map(|name| ast.identifier(name));
                name.is_some_and(|name| self.keywords.contains(&name.as_ref()))
            } else {
                at > 0 && self.positions.contains(&(at - 1))
            };
            if takes_type {
                found.push(child);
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

fn mapping_types(taker: &TypeTaker, ast: &Ast, call: NodeId, has_keywords: bool) -> Vec<NodeId> {
    let mut found = Vec::new();
    for (at, child) in ast.children(call).enumerate().skip(1) {
        if let NodeKind::Keyword(keyword) = ast.kind(child) {
            let is_field = has_keywords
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
    found
}

fn is_typed(taker: &TypeTaker, ast: &Ast, name: Option<TextRange>) -> bool {
    name.is_none_or(|name| taker.keywords.contains(&ast.identifier(name).as_ref()))
}

fn field_types(ast: &Ast, call: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    for (at, child) in ast.children(call).enumerate().skip(1) {
        if let NodeKind::Keyword(keyword) = ast.kind(child) {
            found.extend(keyword_types(ast, keyword.arg, keyword.value));
        } else if at > 1 {
            found.extend(pair_types(ast, child));
        }
    }
    found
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

pub(crate) fn is_typing_module(module: &str) -> bool {
    matches!(module, MYPY | ANNOTATIONS) || MODULES.contains(&module)
}

pub(crate) fn typing_names(model: &Semantic) -> HashSet<NameId> {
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

pub(crate) fn has_typing_star(model: &Semantic) -> bool {
    model.stars.iter().any(|star| {
        let module = star.module.as_deref();
        star.level == 0 && module.is_some_and(is_typing_module)
    })
}

pub(crate) fn call_of(ast: &Ast, name: NodeId) -> Option<(NodeId, NodeId)> {
    let mut function = name;
    let mut node = ast.parent(function)?;
    if matches!(ast.kind(node), NodeKind::Expr(Expr::Attribute { .. })) {
        function = node;
        node = ast.parent(function)?;
    }
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
        return None;
    };
    (func.0 == function.0).then_some((node, function))
}

fn taker(tree: Tree<'_>, function: NodeId) -> Option<&'static TypeTaker> {
    let name = tree.name(function)?;
    let (module, member) = name.path.split_once('.')?;
    if !name.is(&name.path) {
        return None;
    }
    if module == MYPY {
        return ARGUMENTS.contains(&member).then_some(&ARGUMENT);
    }
    named(member).filter(|_| MODULES.contains(&module))
}

pub(crate) fn given_types(function: &str) -> Option<&'static TypeTaker> {
    let forward = FORWARD.iter().find(|taker| taker.name == function);
    forward.or_else(|| named(function))
}

fn named(function: &str) -> Option<&'static TypeTaker> {
    FUNCTIONS.iter().find(|taker| taker.name == function)
}
