use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::builtins::is_builtin;
use crate::id::{BindingId, NameId, QuotedId, ScopeId, SymbolId};
use crate::qualified::{QualifiedName, of_import};
use crate::scope::{Place, Runs, ScopeKind, ancestors};

const END: usize = usize::MAX;

#[derive(Clone, Copy)]
pub(crate) enum Latest {
    Bound(BindingId),
    Unbound,
    Missing,
}

#[derive(Clone, Copy)]
struct Moment {
    order: usize,
    start: usize,
}

impl Moment {
    const END: Self = Self {
        order: END,
        start: END,
    };

    fn later(self) -> Self {
        Self { order: END, ..self }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Tree<'tree> {
    pub(crate) model: &'tree Semantic,
    pub(crate) ast: &'tree Ast,
    pub(crate) quoted: Option<QuotedId>,
    pub(crate) unread: Option<Place>,
}

impl<'tree> Tree<'tree> {
    pub(crate) fn place(self, node: NodeId) -> Place {
        Place {
            quoted: self.quoted,
            node,
        }
    }

    pub(crate) fn is_type(self, node: NodeId) -> bool {
        self.model.in_type_definition(self.place(node))
    }

    pub(crate) fn is_literal(self, node: NodeId) -> bool {
        self.model.in_literal(self.place(node))
    }

    pub(crate) fn latest(self, name: NodeId) -> Latest {
        let model = self.model;
        let found = match self.unread {
            Some(text) => self
                .written(name)
                .and_then(|written| model.names.find(&written))
                .zip(model.scope_of(text))
                .map(|(name, scope)| (name, scope, Moment::END)),
            None => model.reference_at(self.place(name)).map(|id| {
                let reference = model.reference(id);
                let moment = Moment {
                    order: reference.order,
                    start: reference.range.start,
                };
                (reference.name, reference.scope, moment)
            }),
        };
        let Some((name, scope, moment)) = found else {
            return Latest::Missing;
        };
        let is_forward = self.unread.is_some() || self.quoted.is_some();
        let module = model.named.get(&(model.module_scope(), name));
        let forward = module
            .filter(|_| is_forward)
            .and_then(|symbol| last_binding(model, *symbol, moment.later()));
        match forward {
            Some(Latest::Bound(binding)) => Latest::Bound(binding),
            Some(Latest::Unbound | Latest::Missing) | None => latest(model, name, (scope, moment)),
        }
    }

    pub(crate) fn name(self, node: NodeId) -> Option<QualifiedName> {
        let mut attributes = Vec::new();
        let mut head = node;
        while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = self.ast.kind(head) {
            attributes.push(self.ast.identifier(*attr));
            head = *value;
        }
        let written = self.written(head)?;
        let mut name = match self.latest(head) {
            Latest::Bound(id) => {
                let BindingKind::Import(import) = self.model.binding(id).kind else {
                    return None;
                };
                of_import(self.model, import)
            }
            Latest::Missing if is_builtin(&written) => {
                QualifiedName::absolute(format!("builtins.{written}"))
            }
            Latest::Unbound | Latest::Missing => return None,
        };
        for attribute in attributes.iter().rev() {
            name.path.push('.');
            name.path.push_str(attribute);
        }
        Some(name)
    }

    pub(crate) fn written(self, name: NodeId) -> Option<Cow<'tree, str>> {
        if let NodeKind::Expr(Expr::Name { id, .. }) = self.ast.kind(name) {
            return Some(self.ast.identifier(*id));
        }
        None
    }
}

fn latest(model: &Semantic, name: NameId, (from, moment): (ScopeId, Moment)) -> Latest {
    let mut moment = moment;
    let mut sees_class = true;
    for (id, scope) in ancestors(&model.scopes, from) {
        let is_visible = scope.kind != ScopeKind::Class || sees_class;
        if is_visible
            && let Some(symbol) = model.named.get(&(id, name))
            && let Some(found) = last_binding(model, *symbol, moment)
        {
            return found;
        }
        sees_class = sees_class && scope.kind.sees_class();
        if scope.kind.runs() == Runs::Later {
            moment = moment.later();
        }
    }
    Latest::Missing
}

fn last_binding(model: &Semantic, symbol: SymbolId, moment: Moment) -> Option<Latest> {
    let bindings = &model.symbol(symbol).bindings;
    let after = bindings.partition_point(|id| model.binding(*id).order < moment.order);
    let mut handlers = 0_usize;
    for id in bindings.iter().take(after).rev() {
        let binding = model.binding(*id);
        if moment.order != END && binding.is_remote() {
            continue;
        }
        if binding.kind == BindingKind::HandlerEnd {
            handlers += 1;
        } else if handlers > 0 {
            handlers -= usize::from(binding.kind == BindingKind::ExceptHandler);
        } else if is_resolved(model, binding) {
            return Some(Latest::Bound(*id));
        } else if is_deleted_for_sure(model, binding) && !is_hidden_later(model, binding, moment) {
            return Some(Latest::Unbound);
        }
    }
    None
}

fn is_resolved(model: &Semantic, binding: &Binding) -> bool {
    binding.kind.holds_a_value() || model.dialect.stub && binding.kind == BindingKind::Declaration
}

fn is_hidden_later(model: &Semantic, deletion: &Binding, moment: Moment) -> bool {
    model.dialect.stub && moment.start < deletion.range.start
}

fn is_deleted_for_sure(model: &Semantic, binding: &Binding) -> bool {
    binding.kind == BindingKind::Deletion && model.flow.parent(binding.branch).is_none()
}
