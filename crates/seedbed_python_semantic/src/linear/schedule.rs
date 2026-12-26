use std::collections::HashMap;

use seedbed_python::{NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};

use super::region::Regions;
use crate::Semantic;
use crate::binding::{Binding, BindingKind, DeclarationKind};
use crate::id::{BindingId, NameId, ReferenceId, ScopeId};
use crate::reference::Reference;
use crate::scope::{Place, ScopeKind};

#[derive(Clone, Copy)]
pub(super) enum Event {
    Open(ScopeId),
    Bind(BindingId),
    Refer(ReferenceId),
    Declare(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Phase {
    Early,
    Usual,
    Late,
}

type Moment = (usize, Phase, usize);

pub(super) type Globals = HashMap<ScopeId, HashMap<NameId, TextRange>>;

pub(super) struct Schedule {
    pub(super) events: Vec<Event>,
    pub(super) globals: Globals,
    pub(super) deferrals: Vec<Option<Place>>,
    pub(super) regions: Vec<usize>,
    pub(super) scopes: Vec<usize>,
    pub(super) ranks: Vec<usize>,
}

struct Annotated {
    statement: TextRange,
    annotation: TextRange,
    first: usize,
}

struct Planner<'model> {
    model: &'model Semantic,
    ast: &'model Ast,
    written: &'model [Reference],
    early: HashMap<ReferenceId, usize>,
    late: HashMap<u32, usize>,
    annotated: Vec<Annotated>,
    openings: HashMap<u32, ScopeId>,
    planned: Vec<(usize, Moment, Event)>,
}

pub(super) fn schedule(model: &Semantic, ast: &Ast, is_stub: bool) -> Schedule {
    let mut regions = Regions::of(model, ast, is_stub);
    let file = model
        .references
        .partition_point(|reference| reference.place.quoted.is_none());
    let globals = globals(model);
    let mut planner = Planner {
        model,
        ast,
        written: &model.references[..file],
        early: HashMap::new(),
        late: HashMap::new(),
        annotated: Vec::new(),
        openings: globals
            .keys()
            .map(|scope| (model.scope(*scope).place.node.0, *scope))
            .collect(),
        planned: Vec::new(),
    };
    if !model.deferred {
        planner.annotate();
    }
    planner.bindings(&mut regions);
    let (found, deferrals) = planner.references(&mut regions);
    planner.declarations(&regions);
    let ranks = regions.ranks();
    let mut moments = planner.planned;
    moments.sort_by_key(|(region, moment, _)| (ranks[*region], *moment));
    let ids = (0..model.scopes.len()).map(ScopeId::new);
    Schedule {
        events: moments.into_iter().map(|(_, _, event)| event).collect(),
        globals,
        deferrals,
        regions: found,
        scopes: ids.map(|scope| regions.of_scope(scope)).collect(),
        ranks,
    }
}

fn globals(model: &Semantic) -> Globals {
    let mut globals = Globals::new();
    for declaration in &model.declarations {
        let scope = declaration.scope;
        if declaration.kind == DeclarationKind::Global
            && model.scope(scope).kind != ScopeKind::Module
        {
            let names = globals.entry(scope).or_default();
            names.insert(declaration.name, declaration.range);
        }
    }
    globals
}

impl Planner<'_> {
    fn before(&self, start: usize) -> usize {
        self.written
            .partition_point(|reference| reference.range.start < start)
    }

    fn annotate(&mut self) {
        for statement in self.ast.of_kind(NodeType::AnnAssign) {
            let NodeKind::Stmt(Stmt::AnnAssign {
                target, annotation, ..
            }) = self.ast.kind(statement)
            else {
                continue;
            };
            let range = self.ast.range(statement);
            let inside = self.before(range.start)..self.before(range.end);
            let Some(last) = inside.end.checked_sub(1).filter(|_| !inside.is_empty()) else {
                continue;
            };
            let first = self.written[inside.start].order;
            self.late.insert(target.0, self.written[last].order);
            let annotation = self.ast.range(*annotation);
            self.annotated.push(Annotated {
                statement: range,
                annotation,
                first,
            });
            let written = self.written;
            let annotated = inside.filter(|at| {
                let range = written[*at].range;
                annotation.start <= range.start && range.end <= annotation.end
            });
            self.early
                .extend(annotated.map(|at| (ReferenceId::new(at), first)));
        }
        self.annotated
            .sort_unstable_by_key(|found| found.statement.start);
    }

    fn bindings(&mut self, regions: &mut Regions<'_>) {
        for (at, binding) in self.model.bindings.iter().enumerate() {
            let (scope, place) = (binding.written_in, binding.place);
            let region = if binding.kind == BindingKind::NamedExpression {
                regions.of_name(scope, place, binding.order).0
            } else {
                regions.region(scope, place)
            };
            let moment = self.bound(binding);
            let id = BindingId::new(at);
            self.planned.push((region, moment, Event::Bind(id)));
            let is_function =
                binding.kind == BindingKind::Function && binding.place.quoted.is_none();
            let opened = self.openings.get(&binding.place.node.0);
            if let Some(scope) = opened.filter(|_| is_function) {
                let moment = (binding.order, Phase::Early, binding.order);
                self.planned.push((region, moment, Event::Open(*scope)));
            }
        }
        let classes: Vec<_> = self.classes(regions).collect();
        self.planned.extend(classes);
    }

    fn classes(&self, regions: &Regions<'_>) -> impl Iterator<Item = (usize, Moment, Event)> {
        self.openings.values().filter_map(|id| {
            let scope = self.model.scope(*id);
            let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = self.ast.kind(scope.place.node)
            else {
                return None;
            };
            let before = self.before(start(self.ast, *body)?).checked_sub(1);
            let header = before.map_or(0, |at| self.written[at].order);
            let moment = (header.max(scope.order), Phase::Late, scope.order);
            Some((regions.of_scope(*id), moment, Event::Open(*id)))
        })
    }

    fn bound(&self, binding: &Binding) -> Moment {
        let usual = (binding.order, Phase::Usual, binding.order);
        if binding.place.quoted.is_some() {
            return usual;
        }
        let node = binding.place.node;
        if let Some(last) = self.late.get(&node.0) {
            return (binding.order.max(*last), Phase::Late, binding.order);
        }
        if matches!(
            binding.kind,
            BindingKind::Comprehension | BindingKind::NamedExpression
        ) {
            return self.annotated(binding).unwrap_or(usual);
        }
        if !matches!(
            binding.kind,
            BindingKind::ExceptHandler | BindingKind::MatchCapture
        ) {
            return usual;
        }
        let start = self.ast.range(node).start;
        let above = self
            .written
            .partition_point(|reference| reference.order < binding.order);
        let inside = self.written[..above].iter().rev();
        inside
            .take_while(|reference| reference.range.start >= start)
            .last()
            .map_or(usual, |first| (first.order, Phase::Early, binding.order))
    }

    fn annotated(&self, binding: &Binding) -> Option<Moment> {
        let range = binding.range;
        let after = self
            .annotated
            .partition_point(|found| found.statement.start <= range.start);
        let found = self.annotated.get(after.checked_sub(1)?)?;
        if range.end > found.statement.end {
            return None;
        }
        let annotation = found.annotation;
        if annotation.start <= range.start && range.end <= annotation.end {
            return Some((found.first, Phase::Early, binding.order));
        }
        Some((binding.order.max(found.first), Phase::Usual, binding.order))
    }

    fn references(&mut self, regions: &mut Regions<'_>) -> (Vec<usize>, Vec<Option<Place>>) {
        let mut found = Vec::with_capacity(self.model.references.len());
        let mut deferrals = Vec::with_capacity(self.model.references.len());
        for (at, reference) in self.model.references.iter().enumerate() {
            let (region, place) = regions.of_reference(reference);
            let id = ReferenceId::new(at);
            let order = reference.order;
            let moment = self
                .early
                .get(&id)
                .map_or((order, Phase::Usual, order), |first| {
                    (*first, Phase::Early, order)
                });
            self.planned.push((region, moment, Event::Refer(id)));
            found.push(region);
            deferrals.push(place);
        }
        (found, deferrals)
    }

    fn declarations(&mut self, regions: &Regions<'_>) {
        for (at, declaration) in self.model.declarations.iter().enumerate() {
            if self.model.scope(declaration.scope).kind != ScopeKind::Module {
                let moment = (declaration.order, Phase::Usual, declaration.order);
                let region = regions.of_scope(declaration.scope);
                self.planned.push((region, moment, Event::Declare(at)));
            }
        }
    }
}

fn start(ast: &Ast, body: NodeList) -> Option<usize> {
    let first = *ast.list(body).first()?;
    let decorators = decorators(ast, first).and_then(|list| ast.list(list).first());
    Some(ast.range(*decorators.unwrap_or(&first)).start)
}

fn decorators(ast: &Ast, node: NodeId) -> Option<NodeList> {
    if let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. }
        | Stmt::AsyncFunctionDef { decorator_list, .. }
        | Stmt::ClassDef { decorator_list, .. },
    ) = ast.kind(node)
    {
        return Some(*decorator_list);
    }
    None
}
