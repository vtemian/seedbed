use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::OnceLock;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::Semantic;
use crate::builtins::is_builtin;
use crate::id::{BindingId, SymbolId, position};
use crate::qualified::{Named, QualifiedName, of_binding};
use crate::reaching::{reaches, reaching};
use crate::reference::Reference;
use crate::scope::{Place, ScopeKind};

pub(crate) struct Meanings {
    symbols: Vec<OnceLock<Meaning>>,
    callees: OnceLock<Callees>,
}

struct Meaning {
    names: Vec<Option<QualifiedName>>,
    places: Vec<usize>,
    asks_unbound: bool,
}

struct Callees {
    places: Vec<u32>,
    names: Vec<QualifiedName>,
}

impl Meanings {
    pub(crate) fn new(symbols: usize) -> Self {
        Self {
            symbols: (0..symbols).map(|_| OnceLock::new()).collect(),
            callees: OnceLock::new(),
        }
    }

    pub(crate) fn callee(
        &self,
        model: &Semantic,
        ast: &Ast,
        call: NodeId,
    ) -> Option<&QualifiedName> {
        let callees = self.callees.get_or_init(|| Callees::new(model, ast));
        let place = callees.places.get(position(call.0)).copied()?;
        callees.names.get(position(place).checked_sub(1)?)
    }
}

impl Meaning {
    fn new(model: &Semantic, ast: &Ast, id: SymbolId) -> Self {
        let symbol = model.symbol(id);
        let mut known: HashMap<Option<QualifiedName>, usize> = HashMap::new();
        let mut names = Vec::new();
        let mut places = Vec::with_capacity(symbol.bindings.len());
        for binding in &symbol.bindings {
            let name = of_binding(model, ast, model.binding(*binding));
            let place = if names.first() == Some(&name) {
                0
            } else {
                known.get(&name).copied().unwrap_or(names.len())
            };
            if place == names.len() {
                known.insert(name.clone(), place);
                names.push(name);
            }
            places.push(place);
        }
        let asks_unbound = match model.scope(symbol.scope).kind {
            ScopeKind::Class => true,
            ScopeKind::Module => is_builtin(model.name(symbol.name)),
            ScopeKind::Function
            | ScopeKind::Lambda
            | ScopeKind::Comprehension
            | ScopeKind::Generator
            | ScopeKind::TypeParameters
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias
            | ScopeKind::Annotation => false,
        };
        Self {
            names,
            places,
            asks_unbound,
        }
    }

    fn of(&self, bindings: &[BindingId], reached: &[BindingId]) -> Vec<&Option<QualifiedName>> {
        let mut seen = vec![false; self.names.len()];
        let mut found = Vec::new();
        for id in reached {
            let at = bindings.binary_search(id).ok();
            let Some(at) = at.and_then(|at| self.places.get(at).copied()) else {
                continue;
            };
            if !seen[at] {
                seen[at] = true;
                found.push(&self.names[at]);
            }
        }
        found
    }
}

impl Callees {
    fn new(model: &Semantic, ast: &Ast) -> Self {
        let mut callees = Self {
            places: vec![0; ast.tree().nodes.len()],
            names: Vec::new(),
        };
        for call in ast.of_kind(NodeType::Call) {
            let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(call) else {
                continue;
            };
            if let Some(name) = model.qualified_name(ast, Place::file(*func)) {
                callees.names.push(name);
                let place = u32::try_from(callees.names.len()).unwrap_or_default();
                callees.places[position(call.0)] = place;
            }
        }
        callees
    }
}

pub(crate) fn add_reached<'model>(
    model: &'model Semantic,
    ast: &Ast,
    (id, reference): (SymbolId, &Reference),
    found: &mut Named<'model>,
) -> bool {
    let meaning = model.meanings.symbols[id.at()].get_or_init(|| Meaning::new(model, ast, id));
    if let [only] = meaning.names.as_slice()
        && !meaning.asks_unbound
    {
        let is_nameless = only.is_none() && found.is_empty();
        if is_nameless || reaches(model, id, reference) {
            found.add(only.as_ref().map(Cow::Borrowed));
        }
        return false;
    }
    let reached = reaching(model, id, reference);
    found.add_distinct(meaning.of(&model.symbol(id).bindings, &reached.bindings));
    meaning.asks_unbound && reached.may_be_unbound
}
