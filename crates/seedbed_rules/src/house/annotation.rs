use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Annotation, Ast, Constant, Field, NodeType};
use seedbed_python_semantic::{Place, Quoted, QuotedId, Semantic};

use crate::run::FileContext;

const TYPING_MODULES: [&str; 2] = ["typing", "typing_extensions"];
const UNTYPED_FORMS: [&str; 2] = ["Literal", "Annotated"];

pub(crate) type Quotes<'run> = HashMap<(Option<QuotedId>, u32), (QuotedId, &'run Quoted)>;

pub(crate) fn quotes(semantic: &Semantic) -> Quotes<'_> {
    semantic
        .quoted()
        .map(|(id, quoted)| ((quoted.place.quoted, quoted.place.node.0), (id, quoted)))
        .collect()
}

#[derive(Clone, Copy)]
pub(crate) enum Model {
    Known(Option<QuotedId>),
    Unknown,
}

enum Quote<'run> {
    Modelled(QuotedId, &'run Annotation),
    Read(Box<Annotation>),
}

impl Quote<'_> {
    fn parts(&self) -> (&Ast, Model) {
        match self {
            Self::Modelled(id, annotation) => (annotation.ast(), Model::Known(Some(*id))),
            Self::Read(annotation) => (annotation.ast(), Model::Unknown),
        }
    }
}

#[must_use]
pub fn last_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let kind = ast.kind(node);
    if let NodeKind::Expr(Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. }) = kind {
        return Some(ast.identifier(*name));
    }
    None
}

pub fn parameters(ast: &Ast, function: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    ast.children(function)
        .filter(|child| ast.field(*child) == Some(Field::Args))
        .flat_map(|arguments| ast.children(arguments))
        .filter(|child| matches!(ast.kind(*child), NodeKind::Arg(_)))
}

#[must_use]
pub fn child_in(ast: &Ast, parent: NodeId, field: Field) -> Option<NodeId> {
    ast.children(parent)
        .find(|child| ast.field(*child) == Some(field))
}

pub(crate) fn text_holds(ast: &Ast, node: NodeId, parts: &[&str]) -> bool {
    matches!(
        ast.constant(node),
        Some(Constant::Text(text)) if parts.iter().any(|part| text.contains(part))
    )
}

pub(crate) struct TypePositions(Vec<bool>);

impl TypePositions {
    pub(crate) fn contains(&self, node: NodeId) -> bool {
        self.0.get(place(node)) == Some(&true)
    }
}

fn place(node: NodeId) -> usize {
    usize::try_from(node.0).unwrap_or(usize::MAX)
}

pub(crate) struct Typing<'run> {
    ast: &'run Ast,
    semantic: &'run Semantic,
    quotes: Quotes<'run>,
    renamed: HashMap<String, String>,
}

impl<'run> Typing<'run> {
    pub(crate) fn new(file: &FileContext<'run>) -> Self {
        Self {
            ast: file.ast,
            semantic: file.semantic,
            quotes: quotes(file.semantic),
            renamed: renamed_forms(file.ast),
        }
    }

    pub(crate) fn type_positions<F: Fn(NodeId) -> bool>(
        &self,
        ast: &Ast,
        model: Model,
        opens: F,
    ) -> TypePositions {
        let mut found = TypePositions(vec![false; ast.tree().nodes.len()]);
        for node in ast.nodes() {
            if self.is_value(ast, model, node) {
                continue;
            }
            let inherited = ast
                .parent(node)
                .is_some_and(|parent| found.contains(parent));
            if inherited || opens(node) {
                found.0[place(node)] = true;
            }
        }
        found
    }

    pub(crate) fn walk_quoted<F: FnMut(&Ast, NodeId)>(
        &self,
        node: NodeId,
        parts: &[&str],
        mut visit: F,
    ) {
        let first = self.open(self.ast, Model::Known(None), node);
        let mut waiting: Vec<Quote<'_>> = first.into_iter().collect();
        while let Some(quote) = waiting.pop() {
            let (ast, model) = quote.parts();
            let root = ast.root();
            let types = self.type_positions(ast, model, |node| node.0 == root.0);
            ast.nodes().for_each(|node| visit(ast, node));
            let held = ast
                .of_kind(NodeType::Constant)
                .filter(|node| types.contains(*node) && text_holds(ast, *node, parts));
            waiting.extend(held.filter_map(|node| self.open(ast, model, node)));
        }
    }

    fn open(&self, ast: &Ast, model: Model, node: NodeId) -> Option<Quote<'run>> {
        if let Model::Known(within) = model
            && let Some((id, quoted)) = self.quotes.get(&(within, node.0))
        {
            return Some(Quote::Modelled(*id, &quoted.annotation));
        }
        ast.quoted_annotation(node).map(Box::new).map(Quote::Read)
    }

    fn is_value(&self, ast: &Ast, model: Model, node: NodeId) -> bool {
        let Some(parent) = ast.parent(node) else {
            return false;
        };
        if ast.field(node) == Some(Field::Slice) {
            return self.is_subscript_of(ast, model, parent, "Literal");
        }
        let is_slice_tuple = ast.field(parent) == Some(Field::Slice)
            && ast
                .parent(parent)
                .is_some_and(|outer| self.is_subscript_of(ast, model, outer, "Annotated"));
        is_slice_tuple
            && ast
                .children(parent)
                .next()
                .is_some_and(|first| first.0 != node.0)
    }

    fn is_subscript_of(&self, ast: &Ast, model: Model, node: NodeId, form: &str) -> bool {
        let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(node) else {
            return false;
        };
        let Some(written) = last_name(ast, *value) else {
            return false;
        };
        let renamed = self.renamed.get(&*written).is_some_and(|name| name == form);
        if written != form && !renamed {
            return false;
        }
        let Model::Known(quoted) = model else {
            return true;
        };
        let place = Place {
            quoted,
            node: *value,
        };
        let names = self.semantic.qualified_names(self.ast, place);
        if names.is_empty() {
            return written == form;
        }
        names.iter().any(|name| {
            TYPING_MODULES
                .iter()
                .any(|module| name.is(&format!("{module}.{form}")))
        })
    }
}

fn renamed_forms(ast: &Ast) -> HashMap<String, String> {
    let mut found = HashMap::new();
    for node in ast.of_kind(NodeType::Alias) {
        let NodeKind::Alias(alias) = ast.kind(node) else {
            continue;
        };
        let name = ast.identifier(alias.name);
        let Some(asname) = alias.asname.filter(|_| UNTYPED_FORMS.contains(&&*name)) else {
            continue;
        };
        found.insert(ast.identifier(asname).into_owned(), name.into_owned());
    }
    found
}

pub(crate) fn declared_annotation(ast: &Ast, bound: NodeId) -> Option<NodeId> {
    if matches!(ast.kind(bound), NodeKind::Arg(_)) {
        return child_in(ast, bound, Field::Annotation);
    }
    let statement = binding_statement(ast, bound)?;
    let NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) = ast.kind(statement) else {
        return None;
    };
    Some(*annotation)
}

pub(crate) fn assigned_value(ast: &Ast, bound: NodeId) -> Option<NodeId> {
    let statement = binding_statement(ast, bound)?;
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind {
        let is_target = ast.list(*targets).iter().any(|target| target.0 == bound.0);
        return is_target.then_some(*value);
    }
    child_in(ast, statement, Field::Value)
        .filter(|_| matches!(kind, NodeKind::Stmt(Stmt::AnnAssign { .. })))
}

fn binding_statement(ast: &Ast, bound: NodeId) -> Option<NodeId> {
    if matches!(ast.kind(bound), NodeKind::Stmt(_)) {
        return Some(bound);
    }
    ast.parent(bound)
}
