use std::borrow::Cow;
use std::collections::{HashMap, VecDeque};

use seedbed_python::{
    Expr, ExprContext, IdentifierList, LiteralKind, Mod, NodeId, NodeKind, NodeList,
    OptionalNodeList, Pattern, TextRange, TypeParam,
};
use seedbed_python_ast::{Annotation, Ast};

use crate::Unparsed;
use crate::binding::{Binding, BindingKind, Declaration};
use crate::expression;
use crate::flow::{Flow, Split};
use crate::id::{BranchId, ImportId, NameId, QuotedId, ReferenceId, ScopeId, position};
use crate::import::{Import, StarImport};
use crate::name::{Names, is_private, mangle};
use crate::quoted::{Quoted, file_range};
use crate::reference::{Reference, ReferenceKind, Resolution};
use crate::scope::{Place, Private, Scope, ScopeKind};
use crate::statement;
use crate::typing::{Reading, Readings};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Special {
    Literal,
    Annotated,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Texts {
    Plain,
    Literal,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Facts {
    pub(crate) scope: Option<ScopeId>,
    pub(crate) reference: Option<ReferenceId>,
    pub(crate) names_types: bool,
    pub(crate) in_literal: bool,
}

pub(crate) struct Pending {
    place: Place,
    annotation: Annotation,
    context: Context,
    before: Before,
}

#[derive(Clone, Copy)]
enum Before {
    File,
    Quoted(QuotedId),
    Unread(Place),
}

pub(crate) struct Draft {
    pub(crate) deferred: bool,
    pub(crate) order: usize,
    pub(crate) names: Names,
    pub(crate) flow: Flow,
    pub(crate) scopes: Vec<Scope>,
    pub(crate) bindings: Vec<Binding>,
    pub(crate) references: Vec<Reference>,
    pub(crate) declarations: Vec<Declaration>,
    pub(crate) imports: Vec<Import>,
    pub(crate) stars: Vec<StarImport>,
    pub(crate) quoted: Vec<Quoted>,
    pub(crate) trees: Vec<Vec<Facts>>,
    pub(crate) specials: HashMap<String, Special>,
    pub(crate) pending: VecDeque<Pending>,
    pub(crate) unparsed: Vec<Unparsed>,
}

#[derive(Clone, Copy)]
pub(crate) struct Context {
    pub(crate) scope: ScopeId,
    pub(crate) branch: BranchId,
    pub(crate) target: BindingKind,
    pub(crate) unpacked: bool,
    pub(crate) conditional: bool,
    pub(crate) names_types: bool,
    pub(crate) texts: Texts,
}

impl Context {
    pub(crate) fn binds(self, target: BindingKind) -> Self {
        Self {
            target,
            unpacked: false,
            ..self
        }
    }

    pub(crate) fn within(self, branch: BranchId) -> Self {
        Self { branch, ..self }
    }

    pub(crate) fn conditional(self) -> Self {
        Self {
            conditional: true,
            ..self
        }
    }

    pub(crate) fn unconditional(self) -> Self {
        Self {
            conditional: false,
            ..self
        }
    }

    pub(crate) fn names_types(self, names_types: bool) -> Self {
        Self {
            names_types,
            ..self
        }
    }

    pub(crate) fn literal(self) -> Self {
        Self {
            texts: Texts::Literal,
            ..self
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Definition {
    pub(crate) kind: BindingKind,
    pub(crate) name: TextRange,
    pub(crate) node: NodeId,
}

enum Step {
    Visit(NodeId, Context),
    Bind(Definition, Context),
}

pub(crate) struct Walker<'walk> {
    pub(crate) ast: &'walk Ast,
    pub(crate) draft: &'walk mut Draft,
    readings: &'walk Readings<'walk>,
    unread: Option<Readings<'walk>>,
    annotation: Option<&'walk Annotation>,
    outer: Option<QuotedId>,
    tree: Option<QuotedId>,
    before: Before,
    steps: Vec<Step>,
}

pub(crate) fn walk(ast: &Ast, deferred: bool, readings: &Readings<'_>) -> Draft {
    let mut draft = Draft {
        deferred,
        order: 0,
        names: Names::default(),
        flow: Flow::default(),
        scopes: Vec::new(),
        bindings: Vec::new(),
        references: Vec::new(),
        declarations: Vec::new(),
        imports: Vec::new(),
        stars: Vec::new(),
        quoted: Vec::new(),
        trees: Vec::new(),
        specials: HashMap::new(),
        pending: VecDeque::new(),
        unparsed: Vec::new(),
    };
    draft
        .specials
        .insert("Literal".to_owned(), Special::Literal);
    draft
        .specials
        .insert("Annotated".to_owned(), Special::Annotated);
    let branch = draft.flow.root();
    draft.scopes.push(Scope {
        kind: ScopeKind::Module,
        place: Place::file(ast.root()),
        parent: None,
        order: 0,
        branch,
        private: None,
    });
    let context = Context {
        scope: ScopeId::new(0),
        branch,
        target: BindingKind::Assignment,
        unpacked: false,
        conditional: false,
        names_types: false,
        texts: Texts::Plain,
    };
    let mut walker = Walker {
        ast,
        draft: &mut draft,
        readings,
        unread: None,
        annotation: None,
        outer: None,
        tree: None,
        before: Before::File,
        steps: Vec::new(),
    };
    walker.run(context);
    while let Some(pending) = draft.pending.pop_front() {
        walk_quoted(&mut draft, pending, readings);
    }
    draft
}

fn walk_quoted(draft: &mut Draft, pending: Pending, readings: &Readings<'_>) {
    let id = QuotedId::new(draft.quoted.len());
    let unread = match pending.before {
        Before::File | Before::Quoted(_) => None,
        Before::Unread(place) => readings.of_unread(place, pending.annotation.ast()),
    };
    let mut walker = Walker {
        ast: pending.annotation.ast(),
        draft,
        readings,
        unread,
        annotation: Some(&pending.annotation),
        outer: pending.place.quoted,
        tree: Some(id),
        before: pending.before,
        steps: Vec::new(),
    };
    walker.run(pending.context);
    draft.quoted.push(Quoted {
        place: pending.place,
        annotation: pending.annotation,
    });
}

impl<'walk> Walker<'walk> {
    fn run(&mut self, context: Context) {
        let nodes = self.ast.tree().nodes.len();
        self.draft.trees.push(vec![Facts::default(); nodes]);
        self.steps.push(Step::Visit(self.ast.root(), context));
        while let Some(step) = self.steps.pop() {
            let mark = self.steps.len();
            match step {
                Step::Visit(node, context) => self.enter(node, context),
                Step::Bind(definition, context) => self.define(definition, context),
            }
            self.steps[mark..].reverse();
        }
    }

    fn enter(&mut self, node: NodeId, context: Context) {
        self.locate(node, context.scope);
        let context = match self.reading(node) {
            Some(Reading::Type) => context.names_types(true),
            Some(Reading::Value) => context.names_types(false),
            Some(Reading::Literal) => context.literal(),
            Some(Reading::AsAround) | None => context,
        };
        if let Some(facts) = self.facts(node) {
            facts.names_types = context.names_types;
            facts.in_literal = context.texts == Texts::Literal;
        }
        let ast = self.ast;
        match ast.kind(node) {
            NodeKind::Stmt(statement) => statement::enter(self, node, statement, context),
            NodeKind::Expr(expression) => expression::enter(self, node, expression, context),
            NodeKind::Pattern(pattern) => self.pattern(node, pattern, context),
            NodeKind::TypeParam(parameter) => self.type_parameter(node, parameter, context),
            NodeKind::ExceptHandler(handler) => statement::handler(self, node, handler, context),
            NodeKind::Mod(Mod::Module { .. }) => self.children(node, context),
            NodeKind::Mod(
                Mod::Interactive { .. } | Mod::Expression { .. } | Mod::FunctionType { .. },
            )
            | NodeKind::Comprehension(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::TypeIgnore(_) => self.children(node, context),
        }
    }

    fn pattern(&mut self, node: NodeId, pattern: &Pattern, context: Context) {
        self.children(node, context);
        let name = match pattern {
            Pattern::MatchStar { name } | Pattern::MatchAs { name, .. } => *name,
            Pattern::MatchMapping { rest, .. } => *rest,
            Pattern::MatchValue { .. }
            | Pattern::MatchSingleton { .. }
            | Pattern::MatchSequence { .. }
            | Pattern::MatchClass { .. }
            | Pattern::MatchOr { .. } => None,
        };
        if let Some(name) = name {
            self.bind(node, BindingKind::MatchCapture, name, context);
        }
    }

    fn type_parameter(&mut self, node: NodeId, parameter: &TypeParam, context: Context) {
        let (name, bound, default) = match parameter {
            TypeParam::TypeVar {
                name,
                bound,
                default_value,
            } => (*name, *bound, *default_value),
            TypeParam::ParamSpec {
                name,
                default_value,
            }
            | TypeParam::TypeVarTuple {
                name,
                default_value,
            } => (*name, None, *default_value),
        };
        self.bind(node, BindingKind::TypeParameter, name, context);
        for value in [bound, default].into_iter().flatten() {
            let inner = self.open(ScopeKind::TypeVariable, node, context);
            self.visit(value, inner.names_types(true));
        }
    }

    pub(crate) fn children(&mut self, node: NodeId, context: Context) {
        let ast = self.ast;
        self.steps
            .extend(ast.children(node).map(|child| Step::Visit(child, context)));
    }

    pub(crate) fn visit(&mut self, node: NodeId, context: Context) {
        self.steps.push(Step::Visit(node, context));
    }

    pub(crate) fn visit_all(&mut self, nodes: NodeList, context: Context) {
        let nodes = self.list(nodes);
        self.steps
            .extend(nodes.iter().map(|node| Step::Visit(*node, context)));
    }

    pub(crate) fn bind(
        &mut self,
        node: NodeId,
        kind: BindingKind,
        name: TextRange,
        context: Context,
    ) {
        let definition = Definition { kind, name, node };
        self.steps.push(Step::Bind(definition, context));
    }

    pub(crate) fn list(&self, list: NodeList) -> &'walk [NodeId] {
        let ast = self.ast;
        ast.list(list)
    }

    pub(crate) fn optional_list(&self, list: OptionalNodeList) -> &'walk [Option<NodeId>] {
        let ast = self.ast;
        ast.optional_list(list)
    }

    pub(crate) fn identifiers(&self, list: IdentifierList) -> &'walk [TextRange] {
        let start = position(list.start);
        let ast = self.ast;
        &ast.tree().identifiers[start..start + position(list.len)]
    }

    pub(crate) fn locate(&mut self, node: NodeId, scope: ScopeId) {
        if let Some(facts) = self.facts(node) {
            facts.scope = Some(scope);
        }
    }

    fn facts(&mut self, node: NodeId) -> Option<&mut Facts> {
        self.draft.trees.last_mut()?.get_mut(position(node.0))
    }

    pub(crate) fn place(&self, node: NodeId) -> Place {
        Place {
            quoted: self.tree,
            node,
        }
    }

    fn range(&self, range: TextRange) -> TextRange {
        match self.annotation {
            Some(annotation) => file_range(&self.draft.quoted, self.outer, annotation.place(range)),
            None => range,
        }
    }

    pub(crate) fn tick(&mut self) -> usize {
        self.draft.order += 1;
        self.draft.order
    }

    pub(crate) fn open(&mut self, kind: ScopeKind, node: NodeId, context: Context) -> Context {
        let scope = Scope {
            kind,
            place: self.place(node),
            parent: Some(context.scope),
            order: self.tick(),
            branch: context.branch,
            private: self.draft.scopes[context.scope.at()].private,
        };
        self.draft.scopes.push(scope);
        Context {
            scope: ScopeId::new(self.draft.scopes.len() - 1),
            branch: self.draft.flow.root(),
            conditional: false,
            names_types: false,
            ..context
        }
    }

    pub(crate) fn split(&mut self, context: Context, split: Split) -> Context {
        context.within(self.draft.flow.split(context.branch, split))
    }

    pub(crate) fn keep_private(&mut self, scope: ScopeId, class: TextRange, parameters_only: bool) {
        let ast = self.ast;
        let class = self.draft.names.intern(&ast.identifier(class));
        self.draft.scopes[scope.at()].private = Some(Private {
            class,
            parameters_only,
        });
    }

    pub(crate) fn intern(&mut self, range: TextRange, scope: ScopeId) -> NameId {
        let ast = self.ast;
        let text = ast.identifier(range);
        let text = match text.split_once('.') {
            Some((first, _)) => Cow::Owned(first.to_owned()),
            None => text,
        };
        if is_private(&text)
            && let Some(private) = self.draft.scopes[scope.at()].private
            && (!private.parameters_only || self.is_type_parameter(&text, scope))
        {
            let class = self.draft.names.text(private.class).to_owned();
            return self.draft.names.intern(&mangle(&text, &class));
        }
        self.draft.names.intern(&text)
    }

    fn is_type_parameter(&self, text: &str, scope: ScopeId) -> bool {
        crate::scope::ancestors(&self.draft.scopes, scope)
            .find(|(_, scope)| scope.kind == ScopeKind::TypeParameters)
            .is_some_and(|(_, scope)| self.declares_type_parameter(text, scope.place.node))
    }

    fn declares_type_parameter(&self, text: &str, owner: NodeId) -> bool {
        self.ast.children(owner).any(|child| {
            let NodeKind::TypeParam(parameter) = self.ast.kind(child) else {
                return false;
            };
            let (TypeParam::TypeVar { name, .. }
            | TypeParam::ParamSpec { name, .. }
            | TypeParam::TypeVarTuple { name, .. }) = parameter;
            self.ast.identifier(*name) == text
        })
    }

    pub(crate) fn define(&mut self, definition: Definition, context: Context) {
        self.locate(definition.node, context.scope);
        let name = self.intern(definition.name, context.scope);
        let order = self.tick();
        self.draft.bindings.push(Binding {
            kind: definition.kind,
            name,
            range: self.range(definition.name),
            place: self.place(definition.node),
            scope: context.scope,
            written_in: context.scope,
            unpacked: context.unpacked,
            order,
            branch: context.branch,
        });
    }

    pub(crate) fn refer(
        &mut self,
        node: NodeId,
        name: TextRange,
        kind: ReferenceKind,
        context: Context,
    ) {
        let id = ReferenceId::new(self.draft.references.len());
        let reference = Reference {
            kind,
            name: self.intern(name, context.scope),
            range: self.range(name),
            place: self.place(node),
            scope: context.scope,
            resolution: Resolution::Unresolved,
            fallback: None,
            order: self.tick(),
            branch: context.branch,
        };
        self.draft.references.push(reference);
        if let Some(facts) = self.facts(node) {
            facts.reference = Some(id);
        }
    }

    pub(crate) fn import(&mut self, import: Import) -> BindingKind {
        self.draft.imports.push(import);
        BindingKind::Import(ImportId::new(self.draft.imports.len() - 1))
    }

    pub(crate) fn quote(&mut self, node: NodeId, context: Context) {
        let ast = self.ast;
        let annotation = ast.quoted_annotation(node);
        if annotation.as_ref().is_none_or(Annotation::is_indented) {
            let range = self.range(ast.range(node));
            let place = self.place(node);
            self.draft.unparsed.push(Unparsed { place, range });
        }
        let Some(annotation) = annotation else {
            return;
        };
        let kind = self.draft.scopes[context.scope.at()].kind;
        let context = if kind.is_type_scope() {
            context
        } else {
            self.open(ScopeKind::Annotation, node, context)
                .names_types(true)
        };
        let before = self.before_quoted(node);
        self.draft.pending.push_back(Pending {
            before,
            place: self.place(node),
            annotation,
            context,
        });
    }

    pub(crate) fn reading(&self, node: NodeId) -> Option<Reading> {
        let quoted = match self.before {
            Before::File => None,
            Before::Quoted(id) => Some(id),
            Before::Unread(_) => return self.unread.as_ref()?.get(Place::file(node)),
        };
        self.readings.get(Place { quoted, node })
    }

    fn before_quoted(&self, text: NodeId) -> Before {
        let quoted = match self.before {
            Before::File => None,
            Before::Quoted(id) => Some(id),
            Before::Unread(place) => return Before::Unread(place),
        };
        let place = Place { quoted, node: text };
        let known = self.readings.quoted_at(place);
        known.map_or(Before::Unread(place), Before::Quoted)
    }

    pub(crate) fn special(&self, node: NodeId) -> Option<Special> {
        let NodeKind::Expr(Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. }) =
            self.ast.kind(node)
        else {
            return None;
        };
        self.draft
            .specials
            .get(self.ast.identifier(*name).as_ref())
            .copied()
    }

    pub(crate) fn is_text(&self, node: NodeId) -> bool {
        matches!(
            self.ast.kind(node),
            NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Str)
        )
    }

    pub(crate) fn is_name(&self, node: NodeId) -> Option<(TextRange, ExprContext)> {
        if let NodeKind::Expr(Expr::Name { id, ctx }) = self.ast.kind(node) {
            return Some((*id, *ctx));
        }
        None
    }
}
