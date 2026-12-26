use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, Reference, ReferenceId, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::pyflakes_names::forward_errors;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNDEFINED_NAME: Rule = Rule {
    name: "undefined-name",
    summary: "a name that nothing defines",
    advice: "define or import the name",
    origin: Origin::Ruff("F821"),
    exempt_roles: &[],
    check: Check::File(undefined_names),
};

pub(super) const FORWARD_ANNOTATION_SYNTAX_ERROR: Rule = Rule {
    name: "forward-annotation-syntax-error",
    summary: "a quoted annotation that is not an expression",
    advice: "write an expression inside the quotes",
    origin: Origin::Ruff("F722"),
    exempt_roles: &[],
    check: Check::File(forward_annotations),
};

fn undefined_names(file: &FileContext<'_>, found: &mut Diagnostics) {
    let linear = binding_facts::linear(file);
    let mut undefined = file
        .semantic
        .references()
        .zip(linear.targets())
        .filter(|(_, target)| **target == Target::Undefined)
        .map(|(found, _)| found)
        .peekable();
    if undefined.peek().is_none() {
        return;
    }
    let guarded = Guarded::of(file);
    for (id, reference) in undefined {
        if is_package_path(file, reference) || guarded.excuse(file, id) {
            continue;
        }
        let name = file.semantic.name(reference.name);
        let message = format!("undefined name `{name}`");
        found.push_range(&file.place, range(file, reference), message);
    }
}

pub(super) fn range(file: &FileContext<'_>, reference: &Reference) -> TextRange {
    let place = reference.place;
    place.quoted.map_or(reference.range, |quoted| {
        file.semantic.reported_range(quoted, place.node)
    })
}

fn is_package_path(file: &FileContext<'_>, reference: &Reference) -> bool {
    file.semantic.name(reference.name) == "__path__" && file.place.path.ends_with("__init__.py")
}

struct Guarded {
    bodies: Vec<(TextRange, Option<usize>)>,
}

impl Guarded {
    fn of(file: &FileContext<'_>) -> Self {
        let mut ranges = guarded_bodies(file);
        ranges.sort_unstable_by_key(|range| (range.start, usize::MAX - range.end));
        let mut bodies: Vec<(TextRange, Option<usize>)> = Vec::with_capacity(ranges.len());
        for range in ranges {
            let above = bodies.len().checked_sub(1);
            let outer = enclosing(&bodies, above, range);
            bodies.push((range, outer));
        }
        Self { bodies }
    }

    fn excuse(&self, file: &FileContext<'_>, id: ReferenceId) -> bool {
        let range = file.semantic.reference(id).range;
        let above = self
            .bodies
            .partition_point(|(body, _)| body.start <= range.start)
            .checked_sub(1);
        let Some(body) = enclosing(&self.bodies, above, range) else {
            return false;
        };
        let deferral = binding_facts::linear(file).deferral(id);
        deferral.is_none_or(|place| {
            let deferred = file.semantic.range(file.ast, place);
            !holds(self.bodies[body].0, deferred)
        })
    }
}

fn enclosing(
    bodies: &[(TextRange, Option<usize>)],
    from: Option<usize>,
    range: TextRange,
) -> Option<usize> {
    let mut next = from;
    while let Some(at) = next {
        let (body, outer) = bodies[at];
        if holds(body, range) {
            return Some(at);
        }
        next = outer;
    }
    None
}

fn holds(outer: TextRange, inner: TextRange) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn holds_any(ranges: &[TextRange], inner: TextRange) -> bool {
    ranges.iter().any(|outer| holds(*outer, inner))
}

fn unchecked_functions(file: &FileContext<'_>) -> Vec<TextRange> {
    let kinds = [NodeType::FunctionDef, NodeType::AsyncFunctionDef];
    file.ast
        .of_kinds(&kinds)
        .filter(|node| {
            let NodeKind::Stmt(
                Stmt::FunctionDef { decorator_list, .. }
                | Stmt::AsyncFunctionDef { decorator_list, .. },
            ) = file.ast.kind(*node)
            else {
                return false;
            };
            file.ast
                .list(*decorator_list)
                .iter()
                .any(|decorator| binding_facts::is_typing(file, *decorator, "no_type_check"))
        })
        .map(|node| file.ast.range(node))
        .collect()
}

fn guarded_bodies(file: &FileContext<'_>) -> Vec<TextRange> {
    let mut found = Vec::new();
    for node in file.ast.of_kinds(&[NodeType::Try, NodeType::TryStar]) {
        let NodeKind::Stmt(Stmt::Try { body, handlers, .. } | Stmt::TryStar { body, handlers, .. }) =
            file.ast.kind(node)
        else {
            continue;
        };
        let body = file.ast.list(*body);
        if let (Some(first), Some(last)) = (body.first(), body.last())
            && handles_name_error(file, *handlers)
        {
            found.push(TextRange {
                start: start(file, *first),
                end: file.ast.range(*last).end,
            });
        }
    }
    found
}

fn start(file: &FileContext<'_>, statement: NodeId) -> usize {
    let start = file.ast.range(statement).start;
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. }
        | Stmt::AsyncFunctionDef { decorator_list, .. }
        | Stmt::ClassDef { decorator_list, .. },
    ) = file.ast.kind(statement)
    else {
        return start;
    };
    let decorator = file.ast.list(*decorator_list).first();
    decorator.map_or(start, |first| file.ast.range(*first).start.min(start))
}

fn handles_name_error(file: &FileContext<'_>, handlers: NodeList) -> bool {
    let caught = file.ast.list(handlers).iter().filter_map(|handler| {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, .. }) =
            file.ast.kind(*handler)
        else {
            return None;
        };
        *type_
    });
    caught.into_iter().any(|caught| {
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = file.ast.kind(caught) {
            return file
                .ast
                .list(*elts)
                .iter()
                .any(|item| is_name_error(file, *item));
        }
        is_name_error(file, caught)
    })
}

fn is_name_error(file: &FileContext<'_>, node: NodeId) -> bool {
    file.semantic
        .qualified_name(file.ast, Place::file(node))
        .is_some_and(|name| name.is("NameError") || name.is("builtins.NameError"))
}

fn forward_annotations(file: &FileContext<'_>, found: &mut Diagnostics) {
    forward_errors::check(file, found);
    let mut unparsed = file.semantic.unparsed().peekable();
    if unparsed.peek().is_none() {
        return;
    }
    let unchecked = unchecked_functions(file);
    for unparsed in unparsed {
        let place = unparsed.place;
        if place.quoted.is_none() && holds_any(&unchecked, file.ast.range(place.node)) {
            continue;
        }
        if file.semantic.is_in_indented(place) {
            continue;
        }
        let range = place.quoted.map_or(unparsed.range, |quoted| {
            file.semantic.reported_range(quoted, place.node)
        });
        let message = "syntax error in forward annotation".to_owned();
        found.push_range(&file.place, range, message);
    }
}
