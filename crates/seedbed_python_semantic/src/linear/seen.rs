use std::collections::HashMap;
use std::sync::OnceLock;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::Ast;

use super::nodes::{Key, Kind, Node, Nodes, Slot};
use super::{Target, is_known};
use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::id::{BindingId, NameId, ScopeId};
use crate::scope::{Place, ScopeKind, ancestors};

const QUOTED: usize = usize::MAX;

pub(super) struct Seen {
    pub(super) nodes: Nodes,
    pub(super) placed: Vec<Option<usize>>,
    pub(super) times: Vec<usize>,
    pub(super) regions: Vec<usize>,
    pub(super) scopes: Vec<usize>,
    pub(super) ranks: Vec<usize>,
    pub(super) minor: u32,
    chains: OnceLock<HashMap<Key, Vec<usize>>>,
}

#[derive(Clone, Copy)]
struct View<'view> {
    model: &'view Semantic,
    ast: &'view Ast,
    time: Option<usize>,
    region: usize,
    scopes: &'view [usize],
    after: Option<TextRange>,
}

impl View<'_> {
    fn holds(self, node: &Node) -> bool {
        if self.time.is_some_and(|time| node.made < time) {
            return true;
        }
        let Some(id) = node.binding else {
            return self.time.is_none();
        };
        let binding = self.model.binding(id);
        let region = self.region_of(binding);
        if region != self.region {
            return self.time.is_none();
        }
        self.after.is_some_and(|after| {
            let settled = settles_at(self.ast, binding);
            settled < after.end || settled == after.end && binding.range.start >= after.start
        })
    }

    fn region_of(self, binding: &Binding) -> usize {
        binding
            .place
            .quoted
            .map_or_else(|| self.scopes[binding.written_in.at()], |_| QUOTED)
    }
}

impl Seen {
    pub(super) fn new(bindings: usize, minor: u32) -> Self {
        Self {
            nodes: Nodes::default(),
            placed: vec![None; bindings],
            times: Vec::new(),
            regions: Vec::new(),
            scopes: Vec::new(),
            ranks: Vec::new(),
            minor,
            chains: OnceLock::new(),
        }
    }

    pub(super) fn node_of(&self, binding: BindingId) -> Option<&Node> {
        self.placed[binding.at()].map(|at| self.nodes.node(at))
    }

    pub(super) fn turn(&self, model: &Semantic, tree: &Ast, place: Place) -> usize {
        let read = model.dialect.stub.then(|| Place {
            node: head(tree, place.node),
            ..place
        });
        let read = read.and_then(|read| model.reference_at(read));
        let region = match (read, place.quoted) {
            (Some(read), _) => Some(self.regions[read.at()]),
            (None, Some(_)) => None,
            (None, None) => model.scope_of(place).map(|scope| self.scopes[scope.at()]),
        };
        region.map_or(usize::MAX, |region| self.ranks[region])
    }

    pub(super) fn latest_bound(&self, scope: ScopeId, name: NameId) -> Option<&Node> {
        let mut next = self.nodes.current((Slot::Own(scope), name));
        while let Some(at) = next {
            let node = self.nodes.node(at);
            if !node.kind.is_unbound() {
                return Some(node);
            }
            next = node.previous;
        }
        None
    }

    pub(super) fn named(
        &self,
        (model, ast): (&Semantic, &Ast),
        (place, after): (Place, Option<TextRange>),
        name: &str,
    ) -> Target {
        let unbound = || {
            if is_known(name, self.minor) {
                Target::Builtin
            } else {
                Target::Undefined
            }
        };
        let from = model.scope_of(place);
        let Some((name, from)) = model.names.find(name).zip(from) else {
            return unbound();
        };
        let reference = model.reference_at(place);
        let region = match (reference, place.quoted) {
            (Some(reference), _) => self.regions[reference.at()],
            (None, Some(_)) => QUOTED,
            (None, None) => self.scopes[from.at()],
        };
        let above = || TextRange {
            start: 0,
            end: model.range(ast, place).start,
        };
        let view = View {
            model,
            ast,
            time: reference.map(|reference| self.times[reference.at()]),
            region,
            scopes: &self.scopes,
            after: after.or_else(|| reference.is_none().then(above)),
        };
        self.look_up(view, (from, name)).unwrap_or_else(unbound)
    }

    fn look_up(&self, view: View<'_>, (from, name): (ScopeId, NameId)) -> Option<Target> {
        let mut is_visible = true;
        for (id, scope) in ancestors(&view.model.scopes, from) {
            let is_seen = scope.kind != ScopeKind::Class || is_visible;
            is_visible = is_visible && scope.kind.sees_class();
            if !is_seen {
                continue;
            }
            let Some(node) = self.last(view, (Slot::Own(id), name)) else {
                continue;
            };
            match node.kind {
                Kind::Annotation => {}
                Kind::Deletion { .. } => return Some(Target::Undefined),
                Kind::HandlerEnd { restored } => {
                    let restored = restored.map(|at| self.nodes.node(at).target());
                    return Some(restored.unwrap_or(Target::Undefined));
                }
                Kind::Value | Kind::Declared { .. } | Kind::Synthetic | Kind::Builtin => {
                    return Some(node.target());
                }
            }
        }
        None
    }

    fn last(&self, view: View<'_>, key: Key) -> Option<&Node> {
        let newest = self.nodes.node(self.nodes.current(key)?);
        if view.holds(newest) {
            return Some(newest);
        }
        newest.previous?;
        let chain = self.chains().get(&key)?;
        let after = chain.partition_point(|at| view.holds(self.nodes.node(*at)));
        after.checked_sub(1).map(|at| self.nodes.node(chain[at]))
    }

    fn chains(&self) -> &HashMap<Key, Vec<usize>> {
        self.chains.get_or_init(|| {
            let mut chains: HashMap<Key, Vec<usize>> = HashMap::new();
            for (at, node) in self.nodes.all().iter().enumerate() {
                chains.entry(node.key).or_default().push(at);
            }
            chains
        })
    }
}

fn head(tree: &Ast, node: NodeId) -> NodeId {
    let mut head = node;
    while let NodeKind::Expr(
        Expr::Call { func: inner, .. }
        | Expr::Attribute { value: inner, .. }
        | Expr::Subscript { value: inner, .. },
    ) = tree.kind(head)
    {
        head = *inner;
    }
    head
}

fn settles_at(ast: &Ast, binding: &Binding) -> usize {
    let node = binding.place.node;
    let end = |node: Option<NodeId>| node.map(|node| ast.range(node).end);
    let end = match binding.kind {
        BindingKind::HandlerEnd => Some(ast.range(node).end + 1),
        BindingKind::NamedExpression => end(ast.parent(node)),
        BindingKind::Assignment
        | BindingKind::AnnotatedAssignment
        | BindingKind::AugmentedAssignment
        | BindingKind::TypeAlias
        | BindingKind::Function
        | BindingKind::Class => end(ast.enclosing_statement(node)),
        BindingKind::For => end(ast
            .enclosing_statement(node)
            .and_then(|node| looped(ast, node))),
        BindingKind::Parameter
        | BindingKind::TypeParameter
        | BindingKind::Import(_)
        | BindingKind::Declaration
        | BindingKind::Comprehension
        | BindingKind::With
        | BindingKind::MatchCapture
        | BindingKind::ExceptHandler
        | BindingKind::Deletion => None,
    };
    end.unwrap_or(binding.range.start)
}

fn looped(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::For { iter, .. } | Stmt::AsyncFor { iter, .. }) = ast.kind(statement)
    else {
        return None;
    };
    Some(*iter)
}
