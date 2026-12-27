use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_semantic::{Binding, Place, Redeclared, ScopeKind, Shadowing};

use crate::diagnostic::Diagnostics;
use crate::message::Message;
use crate::ruff::binding_facts::{self, Flavor};
use crate::ruff::branches;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REDEFINED_WHILE_UNUSED: Rule = Rule {
    name: "redefined-while-unused",
    summary: "a name defined again before its first definition is used",
    advice: "delete one of the definitions",
    origin: Origin::Ruff("F811"),
    exempt_roles: &[],
    check: Check::File(redefinitions),
};

pub(super) const IMPORT_SHADOWED_BY_LOOP_VAR: Rule = Rule {
    name: "import-shadowed-by-loop-var",
    summary: "a loop variable with the name of an import",
    advice: "rename the loop variable",
    origin: Origin::Ruff("F402"),
    exempt_roles: &[],
    check: Check::File(shadowing_loops),
};

pub(super) const UNDEFINED_LOCAL: Rule = Rule {
    name: "undefined-local",
    summary: "a local variable read before it is assigned",
    advice: "rename the local or declare it global or nonlocal",
    origin: Origin::Ruff("F823"),
    exempt_roles: &[],
    check: Check::File(undefined_locals),
};

fn redefinitions(file: &FileContext<'_>, found: &mut Diagnostics) {
    let linear = binding_facts::linear(file);
    for pair in linear.shadowings() {
        if !linear.is_used(pair.earlier) && is_redefinition(file, *pair) {
            let later = file.semantic.binding(pair.later);
            let earlier = file.semantic.binding(pair.earlier);
            let name = file.semantic.name(later.name);
            let line = file.place.lines.position(earlier.range.start).line;
            let message =
                Message::from(format!("redefinition of unused `{name}`")).line(" from line ", line);
            found.push_range(&file.place, later.range, message);
        }
    }
    for again in linear.redeclared() {
        if redefines_declared(file, again) {
            let later = file.semantic.binding(again.later);
            let name = file.semantic.name(later.name);
            let line = file.place.lines.position(again.range.start).line;
            let message =
                Message::from(format!("redefinition of unused `{name}`")).line(" from line ", line);
            found.push_range(&file.place, later.range, message);
        }
    }
}

fn redefines_declared(file: &FileContext<'_>, again: &Redeclared) -> bool {
    let later = file.semantic.binding(again.later);
    let node = later.place.node;
    let is_definition = match binding_facts::flavor(file, later) {
        Flavor::Class
        | Flavor::Function
        | Flavor::Import
        | Flavor::Submodule
        | Flavor::Member
        | Flavor::With
        | Flavor::Export
        | Flavor::Other => true,
        Flavor::Future
        | Flavor::Assignment
        | Flavor::Annotation
        | Flavor::LoopVar
        | Flavor::Unbinding => false,
    };
    is_definition
        && node.0 != again.declared_in.0
        && !binding_facts::is_dummy(file.semantic.name(later.name))
        && binding_facts::is_in_type_checking(file, node)
            == binding_facts::is_in_type_checking(file, again.declared_in)
        && branches::same_branch(file.ast, again.declared_in, node)
}

fn is_redefinition(file: &FileContext<'_>, pair: Shadowing) -> bool {
    let later = file.semantic.binding(pair.later);
    let earlier = file.semantic.binding(pair.earlier);
    let (new, old) = (
        binding_facts::flavor(file, later),
        binding_facts::flavor(file, earlier),
    );
    if new == Flavor::LoopVar || !redefines(file, (later, new), (earlier, old)) {
        return false;
    }
    let ast = file.ast;
    let (here, there) = (later.place.node, earlier.place.node);
    if binding_facts::is_in_type_checking(file, here)
        != binding_facts::is_in_type_checking(file, there)
    {
        return false;
    }
    let is_kept = if pair.same_scope {
        let name = file.semantic.name(later.name);
        (old.is_import() || !binding_facts::is_dummy(name)) && !is_overload(file, there, old)
    } else {
        let scope = file.semantic.scope(earlier.written_in).kind;
        let inner = file.semantic.scope(later.written_in).kind;
        scope != ScopeKind::Class
            && inner != ScopeKind::Class
            && old.is_import()
            && !is_reexport(file, there)
    };
    is_kept && branches::same_branch(ast, there, here)
}

fn redefines(
    file: &FileContext<'_>,
    (later, new): (&Binding, Flavor),
    (earlier, old): (&Binding, Flavor),
) -> bool {
    let is_same_path =
        || binding_facts::imported_path(file, later) == binding_facts::imported_path(file, earlier);
    match new {
        Flavor::Import | Flavor::Member if old == Flavor::Submodule => return is_same_path(),
        Flavor::Submodule if matches!(old, Flavor::Import | Flavor::Submodule | Flavor::Member) => {
            return is_same_path();
        }
        Flavor::Unbinding | Flavor::Annotation | Flavor::Future => return false,
        Flavor::Assignment if old == Flavor::Assignment => return false,
        Flavor::Class
        | Flavor::Function
        | Flavor::Import
        | Flavor::Submodule
        | Flavor::Member
        | Flavor::Assignment
        | Flavor::LoopVar
        | Flavor::With
        | Flavor::Export
        | Flavor::Other => {}
    }
    matches!(
        old,
        Flavor::Class | Flavor::Function | Flavor::Import | Flavor::Member | Flavor::Assignment
    )
}

fn is_overload(file: &FileContext<'_>, node: NodeId, flavor: Flavor) -> bool {
    if flavor != Flavor::Function {
        return false;
    }
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = file.ast.kind(node)
    else {
        return false;
    };
    let decorators = file.ast.list(*decorator_list);
    decorators.iter().any(|decorator| {
        binding_facts::is_typing(file, *decorator, "overload")
            || is_overload_below(file, *decorator)
    })
}

fn is_overload_below(file: &FileContext<'_>, decorator: NodeId) -> bool {
    let place = Place::file(decorator);
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(decorator) else {
        return false;
    };
    seen_name::qualified_name(file, place).is_none()
        && last_in_module(file, &file.ast.identifier(*id)).is_some_and(|binding| {
            let path = binding_facts::imported_path(file, binding);
            matches!(
                path.as_deref(),
                Some("typing.overload" | "typing_extensions.overload")
            )
        })
}

fn last_in_module<'file>(file: &FileContext<'file>, name: &str) -> Option<&'file Binding> {
    let semantic = file.semantic;
    let symbol = semantic.symbol_named(semantic.module_scope(), name)?;
    let last = semantic.symbol(symbol).bindings.last()?;
    Some(semantic.binding(*last))
}

fn is_reexport(file: &FileContext<'_>, node: NodeId) -> bool {
    let NodeKind::Alias(alias) = file.ast.kind(node) else {
        return false;
    };
    alias
        .asname
        .is_some_and(|asname| file.ast.identifier(asname) == file.ast.identifier(alias.name))
}

fn shadowing_loops(file: &FileContext<'_>, found: &mut Diagnostics) {
    for pair in binding_facts::linear(file).shadowings() {
        let later = file.semantic.binding(pair.later);
        let earlier = file.semantic.binding(pair.earlier);
        if binding_facts::flavor(file, later) == Flavor::LoopVar
            && binding_facts::flavor(file, earlier).is_import()
            && branches::same_branch(file.ast, earlier.place.node, later.place.node)
        {
            let name = file.semantic.name(later.name);
            let line = file.place.lines.position(earlier.range.start).line;
            let message = Message::from(format!("import `{name}`"))
                .line(" from line ", line)
                .text(" shadowed by loop variable");
            found.push_range(&file.place, later.range, message);
        }
    }
}

fn undefined_locals(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (binding, read) in binding_facts::linear(file).early_reads() {
        let reference = file.semantic.reference(*read);
        let name = file.semantic.name(file.semantic.binding(*binding).name);
        let message = format!("local variable `{name}` referenced before assignment");
        found.push_range(&file.place, reference.range, message);
    }
}
