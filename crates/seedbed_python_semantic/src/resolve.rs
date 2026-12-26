use std::collections::HashMap;
use std::sync::OnceLock;

use crate::Semantic;
use crate::binding::{DeclarationKind, Symbol};
use crate::builtins::{is_builtin, is_class_attribute, is_module_attribute};
use crate::dialect::Dialect;
use crate::id::{BindingId, NameId, ReferenceId, ScopeId, SymbolId};
use crate::meaning::Meanings;
use crate::reaching::nearest;
use crate::reference::{Reference, Resolution};
use crate::scope::{ScopeKind, ancestors};
use crate::walk::Draft;

type Declared = HashMap<(ScopeId, NameId), DeclarationKind>;

pub(crate) fn resolve(draft: Draft, dialect: Dialect) -> Semantic {
    let mut model = Semantic {
        names: draft.names,
        flow: draft.flow,
        scopes: draft.scopes,
        symbols: Vec::new(),
        named: HashMap::new(),
        remote: HashMap::new(),
        bindings: draft.bindings,
        references: draft.references,
        declarations: draft.declarations,
        imports: draft.imports,
        stars: draft.stars,
        quoted: draft.quoted,
        trees: draft.trees,
        meanings: Meanings::new(0),
        aliases: OnceLock::new(),
        dialect,
        deferred: false,
        unparsed: draft.unparsed,
        linear: OnceLock::new(),
    };
    let declared: Declared = model
        .declarations
        .iter()
        .map(|found| ((found.scope, found.name), found.kind))
        .collect();
    bind(&mut model, &declared);
    refer(&mut model, &declared);
    model.meanings = Meanings::new(model.symbols.len());
    model
}

fn bind(model: &mut Semantic, declared: &Declared) {
    let module = model.module_scope();
    let mut nonlocal = Vec::new();
    for at in 0..model.bindings.len() {
        let id = BindingId::new(at);
        let binding = &model.bindings[at];
        let (scope, name) = (binding.scope, binding.name);
        match declared.get(&(scope, name)) {
            None => attach(model, id, scope),
            Some(DeclarationKind::Global) => attach(model, id, module),
            Some(DeclarationKind::Nonlocal) => nonlocal.push(id),
        }
    }
    let mut touched: Vec<SymbolId> = Vec::new();
    for id in nonlocal {
        let binding = model.binding(id);
        let (scope, name) = (binding.scope, binding.name);
        let owner = enclosing_function(model, scope, name);
        let owner = owner.map_or(scope, |symbol| model.symbol(symbol).scope);
        attach(model, id, owner);
        touched.extend(model.named.get(&(owner, name)));
    }
    touched.sort_unstable();
    touched.dedup();
    for symbol in touched {
        model.symbols[symbol.at()].bindings.sort_unstable();
    }
}

fn attach(model: &mut Semantic, id: BindingId, scope: ScopeId) {
    let binding = &mut model.bindings[id.at()];
    binding.scope = scope;
    let name = binding.name;
    let holds_a_value = binding.kind.holds_a_value();
    let is_remote = binding.is_remote();
    let next = SymbolId::new(model.symbols.len());
    let symbol = *model.named.entry((scope, name)).or_insert(next);
    if symbol == next {
        model.symbols.push(Symbol {
            name,
            scope,
            bindings: Vec::new(),
            references: Vec::new(),
        });
    }
    model.symbols[symbol.at()].bindings.push(id);
    if is_remote && holds_a_value {
        model.remote.entry(symbol).or_default().push(id);
    }
}

fn enclosing_function(model: &Semantic, scope: ScopeId, name: NameId) -> Option<SymbolId> {
    ancestors(&model.scopes, scope)
        .skip(1)
        .filter(|(_, scope)| !matches!(scope.kind, ScopeKind::Class | ScopeKind::Module))
        .find_map(|(scope, _)| model.named.get(&(scope, name)).copied())
}

fn refer(model: &mut Semantic, declared: &Declared) {
    for at in 0..model.references.len() {
        let id = ReferenceId::new(at);
        let (resolution, fallback) = settle(model, declared, id);
        model.references[at].resolution = resolution;
        model.references[at].fallback = fallback;
        if let Resolution::Symbol(symbol) = resolution {
            model.symbols[symbol.at()].references.push(id);
        }
        if let Some(symbol) = fallback {
            model.symbols[symbol.at()].references.push(id);
        }
    }
}

fn settle(
    model: &Semantic,
    declared: &Declared,
    id: ReferenceId,
) -> (Resolution, Option<SymbolId>) {
    let reference = model.reference(id);
    let resolution = lookup(model, declared, reference);
    let Resolution::Symbol(symbol) = resolution else {
        return (resolution, None);
    };
    if model.scope(model.symbol(symbol).scope).kind != ScopeKind::Class {
        return (resolution, None);
    }
    let found = nearest(model, symbol, reference);
    if !found.may_be_unbound {
        return (resolution, None);
    }
    let outside = of_module(model, reference.name);
    if found.bindings.is_empty() {
        return (outside, None);
    }
    if let Resolution::Symbol(fallback) = outside {
        return (resolution, Some(fallback));
    }
    (resolution, None)
}

fn lookup(model: &Semantic, declared: &Declared, reference: &Reference) -> Resolution {
    let name = reference.name;
    let start = reference.scope;
    if let Some(found) = held_by(model, declared, start, name) {
        return found;
    }
    if let Some(class) = visible_class(model, start)
        && let Some(found) = held_by(model, declared, class, name)
    {
        return found;
    }
    for (id, scope) in ancestors(&model.scopes, start).skip(1) {
        let is_class = scope.kind == ScopeKind::Class;
        if is_class && model.name(name) == "__class__" {
            return Resolution::ClassCell(id);
        }
        if !is_class && let Some(found) = held_by(model, declared, id, name) {
            return found;
        }
    }
    of_module(model, name)
}

fn visible_class(model: &Semantic, start: ScopeId) -> Option<ScopeId> {
    ancestors(&model.scopes, start)
        .find(|(_, scope)| !scope.kind.sees_class())
        .filter(|(_, scope)| scope.kind == ScopeKind::Class)
        .map(|(id, _)| id)
}

fn held_by(
    model: &Semantic,
    declared: &Declared,
    scope: ScopeId,
    name: NameId,
) -> Option<Resolution> {
    let kind = model.scope(scope).kind;
    if kind == ScopeKind::Module {
        return None;
    }
    let outer = match declared.get(&(scope, name)) {
        Some(DeclarationKind::Global) => return Some(of_module(model, name)),
        Some(DeclarationKind::Nonlocal) => enclosing_function(model, scope, name),
        None => None,
    };
    if let Some(symbol) = outer.or_else(|| model.named.get(&(scope, name)).copied()) {
        return Some(Resolution::Symbol(symbol));
    }
    (kind == ScopeKind::Class && is_class_attribute(model.name(name)))
        .then_some(Resolution::ClassAttribute)
}

pub(crate) fn of_module(model: &Semantic, name: NameId) -> Resolution {
    if let Some(symbol) = model.named.get(&(model.module_scope(), name)) {
        return Resolution::Symbol(*symbol);
    }
    let text = model.name(name);
    if is_module_attribute(text) {
        return Resolution::ModuleAttribute;
    }
    match (is_builtin(text), model.stars.is_empty()) {
        (true, true) => Resolution::Builtin,
        (true, false) => Resolution::BuiltinOrStar,
        (false, true) => Resolution::Unresolved,
        (false, false) => Resolution::StarImport,
    }
}
