use std::collections::HashMap;

use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{BindingKind, Place, QualifiedName, QuotedId, Resolution, Root};

use crate::diagnostic::Diagnostics;
use crate::ruff::known_stdlib;
use crate::ruff::literals;
use crate::ruff::ruff_collections::names;
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
use crate::run::lowest_minor;

pub(super) const IMPLICIT_OPTIONAL: Rule = Rule {
    name: "implicit-optional",
    summary: "a None default on an annotation that does not allow None",
    advice: "write T | None",
    origin: Origin::Ruff("RUF013"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
enum Target {
    None,
    Any,
    Optional,
    Open,
    Known,
    Literal(Option<Place>),
    Union(Option<Place>),
    Either(Place, Place),
    Annotated(Option<Place>),
    Forward(Place),
}

struct Hints<'file> {
    file: &'file FileContext<'file>,
    quoted: HashMap<(Option<QuotedId>, u32), QuotedId>,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut hints = None;
    for arguments in file.ast.of_kind(NodeType::Arguments) {
        for annotation in defaulted(file.ast, arguments) {
            let hints = hints.get_or_insert_with(|| Hints::of(file));
            if let Some(place) = hints.implicit(Place::file(annotation)) {
                let message = "the None default needs `| None` in the annotation".to_owned();
                found.push_range(&file.place, typing_places::range(file, place), message);
            }
        }
    }
}

fn defaulted(ast: &Ast, arguments: NodeId) -> Vec<NodeId> {
    let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
        return Vec::new();
    };
    let positional = ast
        .list(arguments.posonlyargs)
        .iter()
        .chain(ast.list(arguments.args));
    let defaults = ast.list(arguments.defaults);
    let without = positional.clone().count().saturating_sub(defaults.len());
    let positional = positional
        .skip(without)
        .zip(defaults.iter().map(|next| Some(*next)));
    let keyword = ast
        .list(arguments.kwonlyargs)
        .iter()
        .zip(ast.optional_list(arguments.kw_defaults).iter().copied());
    positional
        .chain(keyword)
        .filter(|(_, default)| default.is_some_and(|value| literals::is_none(ast, value)))
        .filter_map(|(arg, _)| {
            let NodeKind::Arg(arg) = ast.kind(*arg) else {
                return None;
            };
            arg.annotation
        })
        .collect()
}

impl<'file> Hints<'file> {
    fn of(file: &'file FileContext<'file>) -> Self {
        let quoted = file
            .semantic
            .quoted()
            .map(|(id, quoted)| ((quoted.place.quoted, quoted.place.node.0), id))
            .collect();
        Self { file, quoted }
    }

    fn parsed(&self, place: Place) -> Option<Place> {
        let quoted = Some(*self.quoted.get(&(place.quoted, place.node.0))?);
        let node = self
            .file
            .semantic
            .tree(self.file.ast, Place { quoted, ..place })
            .root();
        Some(Place { quoted, node })
    }

    fn is_text(&self, place: Place) -> bool {
        matches!(
            self.file.semantic.tree(self.file.ast, place).kind(place.node),
            NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Str)
        )
    }

    fn is_annotation_text(&self, place: Place) -> bool {
        let tree = self.file.semantic.tree(self.file.ast, place);
        tree.quoted_annotation(place.node).is_some_and(|parsed| {
            let inner = parsed.ast();
            !matches!(
                inner.kind(inner.root()),
                NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Str)
            )
        })
    }

    fn implicit(&self, annotation: Place) -> Option<Place> {
        let mut place = if self.is_text(annotation) {
            self.parsed(annotation)?
        } else {
            annotation
        };
        loop {
            let target = self.target(place)?;
            if matches!(target, Target::None | Target::Optional | Target::Any) {
                return None;
            }
            let Target::Annotated(inner) = target else {
                return (!self.allows_none(target)).then_some(place);
            };
            place = inner?;
        }
    }

    fn target(&self, place: Place) -> Option<Target> {
        let tree = self.file.semantic.tree(self.file.ast, place);
        let at = |node| Place { node, ..place };
        match tree.kind(place.node) {
            NodeKind::Expr(Expr::Subscript { value, slice, .. }) => {
                Some(self.subscripted(at(*value), at(*slice)))
            }
            NodeKind::Expr(Expr::BinOp {
                left,
                op: Operator::BitOr,
                right,
            }) => Some(Target::Either(at(*left), at(*right))),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => self.unsubscripted(place),
        }
    }

    fn unsubscripted(&self, place: Place) -> Option<Target> {
        let tree = self.file.semantic.tree(self.file.ast, place);
        if literals::is_none(tree, place.node) {
            return Some(Target::None);
        }
        if !self.is_text(place) {
            return Some(self.named(place));
        }
        let inner = self.parsed(place)?;
        (!self.is_text(inner)).then_some(Target::Forward(inner))
    }

    fn subscripted(&self, value: Place, slice: Place) -> Target {
        let Some(name) = names::resolved(self.file, value) else {
            return Target::Open;
        };
        match typing_places::typing_member(&name) {
            Some("Optional") => Target::Optional,
            Some("Literal") => Target::Literal(Some(slice)),
            Some("Union") => Target::Union(Some(slice)),
            Some("Annotated") => Target::Annotated(self.elements(slice).first().copied()),
            _ => self.plain(value, &name),
        }
    }

    fn named(&self, place: Place) -> Target {
        let Some(name) = names::resolved(self.file, place) else {
            return Target::Open;
        };
        match typing_places::typing_member(&name) {
            Some("Optional") => Target::Optional,
            Some("Literal") => Target::Literal(None),
            Some("Union") => Target::Union(None),
            Some("Annotated") => Target::Annotated(None),
            Some("Any") => Target::Any,
            Some("Hashable") => Target::Open,
            _ if name.is("builtins.object") || name.is("collections.abc.Hashable") => Target::Open,
            _ => self.plain(place, &name),
        }
    }

    fn plain(&self, place: Place, name: &QualifiedName) -> Target {
        let module = match name.root {
            Root::Absolute => name.path.split('.').next(),
            Root::Relative(_) => self.module(),
            Root::Local => self.module().filter(|_| self.is_definition(place)),
        };
        let minor = lowest_minor(self.file.config);
        let is_known = module.is_some_and(|module| {
            module == "builtins"
                || module == "typing_extensions"
                || known_stdlib::is_known(minor, module)
        });
        if is_known {
            Target::Known
        } else {
            Target::Open
        }
    }

    fn module(&self) -> Option<&'file str> {
        let file = self.file;
        match file.module {
            Some(module) => module.name.split('.').next(),
            None => std::path::Path::new(&file.place.path)
                .file_stem()
                .and_then(|stem| stem.to_str()),
        }
    }

    fn is_definition(&self, place: Place) -> bool {
        let semantic = self.file.semantic;
        let tree = semantic.tree(self.file.ast, place);
        let mut node = place.node;
        while let NodeKind::Expr(Expr::Attribute { value, .. }) = tree.kind(node) {
            node = *value;
        }
        let Some(reference) = semantic.reference_at(Place { node, ..place }) else {
            return false;
        };
        let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
            return false;
        };
        semantic.symbol(symbol).bindings.last().is_some_and(|last| {
            matches!(
                semantic.binding(*last).kind,
                BindingKind::Class | BindingKind::Function
            )
        })
    }

    fn elements(&self, slice: Place) -> Vec<Place> {
        let tree = self.file.semantic.tree(self.file.ast, slice);
        let NodeKind::Expr(Expr::Tuple { elts, .. }) = tree.kind(slice.node) else {
            return vec![slice];
        };
        tree.list(*elts)
            .iter()
            .map(|node| Place {
                node: *node,
                ..slice
            })
            .collect()
    }

    fn visit(&self, part: Place, in_literal: bool, waiting: &mut Vec<Target>) -> bool {
        if in_literal && self.is_text(part) {
            return !self.is_annotation_text(part);
        }
        match self.target(part) {
            None | Some(Target::None) => true,
            Some(found) => {
                if !in_literal || matches!(found, Target::Literal(_)) {
                    waiting.push(found);
                }
                false
            }
        }
    }

    fn allows_none(&self, target: Target) -> bool {
        let mut waiting = vec![target];
        while let Some(target) = waiting.pop() {
            let (parts, in_literal) = match target {
                Target::None | Target::Optional | Target::Any | Target::Open => return true,
                Target::Known => (Vec::new(), false),
                Target::Literal(slice) => (
                    slice.map_or_else(Vec::new, |slice| self.elements(slice)),
                    true,
                ),
                Target::Union(slice) => (
                    slice.map_or_else(Vec::new, |slice| self.elements(slice)),
                    false,
                ),
                Target::Either(left, right) => (vec![left, right], false),
                Target::Annotated(inner) => (inner.into_iter().collect(), false),
                Target::Forward(inner) => (vec![inner], false),
            };
            if parts
                .into_iter()
                .any(|part| self.visit(part, in_literal, &mut waiting))
            {
                return true;
            }
        }
        false
    }
}
