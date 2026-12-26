use std::collections::{HashMap, VecDeque};

use seedbed_python_ast::Ast;

use super::stub::{Delay, Delays};
use crate::Semantic;
use crate::id::{QuotedId, ScopeId};
use crate::reference::Reference;
use crate::scope::{Place, ScopeKind};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Queue {
    Base,
    Function,
    Type,
    Lambda,
    Annotation,
    Text,
}

const QUEUES: [Queue; 6] = [
    Queue::Base,
    Queue::Function,
    Queue::Type,
    Queue::Lambda,
    Queue::Annotation,
    Queue::Text,
];

struct Region {
    queue: Queue,
    parent: usize,
    order: usize,
    place: Option<Place>,
}

pub(super) struct Regions<'model> {
    model: &'model Semantic,
    ast: &'model Ast,
    is_stub: bool,
    found: Vec<Region>,
    scopes: Vec<usize>,
    texts: Vec<Option<usize>>,
    delayed: HashMap<(usize, Delay), usize>,
    delays: Delays,
}

impl<'model> Regions<'model> {
    pub(super) fn of(model: &'model Semantic, ast: &'model Ast, is_stub: bool) -> Self {
        let mut found = Self {
            model,
            ast,
            is_stub,
            found: vec![Region {
                queue: Queue::Base,
                parent: 0,
                order: 0,
                place: None,
            }],
            scopes: Vec::with_capacity(model.scopes.len()),
            texts: vec![None; model.quoted.len()],
            delayed: HashMap::new(),
            delays: Delays::default(),
        };
        for scope in &model.scopes {
            let outer = scope
                .parent
                .map_or(0, |parent| found.region(parent, scope.place));
            let queue = match scope.kind {
                ScopeKind::Function => Some(Queue::Function),
                ScopeKind::Lambda => Some(Queue::Lambda),
                ScopeKind::TypeVariable | ScopeKind::TypeAlias => Some(Queue::Type),
                ScopeKind::Annotation => Some(Queue::Annotation),
                ScopeKind::Module
                | ScopeKind::Class
                | ScopeKind::Comprehension
                | ScopeKind::Generator
                | ScopeKind::TypeParameters => None,
            };
            let region = queue.map_or(outer, |queue| {
                found.add(queue, outer, scope.order, Some(scope.place))
            });
            found.scopes.push(region);
        }
        found
    }

    fn add(&mut self, queue: Queue, parent: usize, order: usize, place: Option<Place>) -> usize {
        self.found.push(Region {
            queue,
            parent,
            order,
            place,
        });
        self.found.len() - 1
    }

    pub(super) fn region(&mut self, scope: ScopeId, place: Place) -> usize {
        match place.quoted {
            Some(quoted) if self.model.scope(scope).place.quoted != place.quoted => {
                self.text(quoted)
            }
            Some(_) | None => self.scopes[scope.at()],
        }
    }

    pub(super) fn of_scope(&self, scope: ScopeId) -> usize {
        self.scopes[scope.at()]
    }

    fn text(&mut self, quoted: QuotedId) -> usize {
        let mut waiting = Vec::new();
        let mut next = Some(quoted);
        while let Some(id) = next.filter(|id| self.texts[id.at()].is_none()) {
            waiting.push(id);
            next = self.model.quoted[id.at()].place.quoted;
        }
        for id in waiting.into_iter().rev() {
            let place = self.model.quoted[id.at()].place;
            let holder = self.model.scope_of(place);
            let holder = holder.unwrap_or_else(|| self.model.module_scope());
            let is_apart = self.model.scope(holder).place.quoted != place.quoted;
            let parent = place
                .quoted
                .filter(|_| is_apart)
                .and_then(|outer| self.texts[outer.at()])
                .unwrap_or_else(|| self.scopes[holder.at()]);
            let region = self.add(Queue::Text, parent, id.at(), Some(place));
            self.texts[id.at()] = Some(region);
        }
        self.texts[quoted.at()].unwrap_or_default()
    }

    pub(super) fn of_reference(&mut self, reference: &Reference) -> (usize, Option<Place>) {
        self.of_name(reference.scope, reference.place, reference.order)
    }

    pub(super) fn of_name(
        &mut self,
        scope: ScopeId,
        place: Place,
        order: usize,
    ) -> (usize, Option<Place>) {
        let region = self.region(scope, place);
        let found = &self.found[region];
        let is_type = found.place.is_some()
            && matches!(found.queue, Queue::Type | Queue::Annotation | Queue::Text);
        if !self.is_stub || is_type || place.quoted.is_some() {
            return (region, found.place);
        }
        let Some(delay) = self.delays.of(self.model, self.ast, place.node) else {
            return (region, found.place);
        };
        if let Some(delayed) = self.delayed.get(&(region, delay)) {
            return (*delayed, Some(place));
        }
        let queue = match delay {
            Delay::Base => Queue::Base,
            Delay::Type => Queue::Annotation,
        };
        let delayed = self.add(queue, region, order, Some(place));
        self.delayed.insert((region, delay), delayed);
        (delayed, Some(place))
    }

    pub(super) fn ranks(&self) -> Vec<usize> {
        let mut inner = vec![Vec::new(); self.found.len()];
        for (at, region) in self.found.iter().enumerate().skip(1) {
            inner[region.parent].push(at);
        }
        for regions in &mut inner {
            regions.sort_by_key(|at| self.found[*at].order);
        }
        let mut ranks = vec![0; self.found.len()];
        let mut rank = 0;
        let mut waiting = Waiting::default();
        waiting.push(&self.found, &inner[0]);
        while let Some(next) = waiting.next() {
            rank += 1;
            ranks[next] = rank;
            waiting.push(&self.found, &inner[next]);
        }
        ranks
    }
}

#[derive(Default)]
struct Waiting {
    queues: [VecDeque<usize>; 6],
    current: usize,
}

impl Waiting {
    fn push(&mut self, regions: &[Region], found: &[usize]) {
        for at in found {
            let queue = regions[*at].queue;
            let mut waiting = QUEUES.iter().zip(&mut self.queues);
            if let Some((_, waiting)) = waiting.find(|(kind, _)| **kind == queue) {
                waiting.push_back(*at);
            }
        }
    }

    fn next(&mut self) -> Option<usize> {
        for _ in 0..=QUEUES.len() {
            if let Some(found) = self.queues[self.current].pop_front() {
                return Some(found);
            }
            self.current = (self.current + 1) % QUEUES.len();
        }
        None
    }
}
