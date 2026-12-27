use std::collections::HashMap;

use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, QualifiedName, ScopeKind};

use super::casing::{is_ignored, is_lowercase};
use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::class_bases::{self, Kin};
use crate::ruff::method_kind::{MethodKind, method_kind};
use crate::ruff::resolved_names;
use crate::ruff::seen_name::{self, When};
use crate::ruff::sites;
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const METACLASSES: [&str; 5] = [
    ".type",
    "builtins.type",
    "abc.ABCMeta",
    "enum.EnumMeta",
    "enum.EnumType",
];

pub(super) const INVALID_ARGUMENT_NAME: Rule = Rule {
    name: "invalid-argument-name",
    summary: "an argument name that is not lower case",
    advice: "write the name in snake_case",
    origin: Origin::Ruff("N803"),
    exempt_roles: &[],
    check: Check::File(argument_names),
};

pub(super) const INVALID_FIRST_ARGUMENT_NAME_FOR_CLASS_METHOD: Rule = Rule {
    name: "invalid-first-argument-name-for-class-method",
    summary: "a class method whose first argument is not cls",
    advice: "name the first argument cls",
    origin: Origin::Ruff("N804"),
    exempt_roles: &[],
    check: Check::File(class_method_receivers),
};

pub(super) const INVALID_FIRST_ARGUMENT_NAME_FOR_METHOD: Rule = Rule {
    name: "invalid-first-argument-name-for-method",
    summary: "a method whose first argument is not self",
    advice: "name the first argument self",
    origin: Origin::Ruff("N805"),
    exempt_roles: &[],
    check: Check::File(method_receivers),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Receiver {
    Instance,
    Class,
}

#[derive(Clone, Copy)]
enum Metaclass {
    Yes,
    Maybe,
    No,
}

pub(super) fn enclosing_kind(file: &FileContext<'_>, place: Place) -> Option<ScopeKind> {
    enclosing(file, place).map(|(kind, _)| kind)
}

fn enclosing(file: &FileContext<'_>, place: Place) -> Option<(ScopeKind, NodeId)> {
    let mut next = file.semantic.scope_of(place);
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if scope.kind != ScopeKind::TypeParameters {
            return Some((scope.kind, scope.place.node));
        }
        next = scope.parent;
    }
    None
}

fn decorators(ast: &Ast, function: NodeId) -> &[NodeId] {
    if let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = ast.kind(function)
    {
        return ast.list(*decorator_list);
    }
    &[]
}

pub(super) fn is_decorated_as(file: &FileContext<'_>, function: NodeId, members: &[&str]) -> bool {
    decorators(file.ast, function).iter().any(|decorator| {
        let name = seen_name::qualified_name(file, Place::file(*decorator));
        let member = name.as_ref().and_then(typing_places::typing_member);
        member.is_some_and(|member| members.contains(&member))
    })
}

fn argument_names(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Arg) {
        let NodeKind::Arg(argument) = site.ast.kind(site.node) else {
            continue;
        };
        let name = site.ast.identifier(argument.arg);
        if is_lowercase(&name) || is_ignored(&name) {
            continue;
        }
        if site.quoted.is_none() && is_overriding_method(file, site.node) {
            continue;
        }
        let message = format!("argument name `{name}` should be lowercase");
        let range = with_stars(site.ast, site.node, site.range(site.node));
        found.push_range(&file.place, range, message);
    }
}

fn with_stars(ast: &Ast, node: NodeId, range: TextRange) -> TextRange {
    let Some(NodeKind::Arguments(arguments)) = ast.parent(node).map(|parent| ast.kind(parent))
    else {
        return range;
    };
    let is_variadic = [arguments.vararg, arguments.kwarg]
        .iter()
        .flatten()
        .any(|variadic| variadic.0 == node.0);
    if !is_variadic {
        return range;
    }
    let before = ast.text(TextRange {
        start: 0,
        end: ast.range(node).start,
    });
    let spaced = before.trim_end_matches([' ', '\t', '\x0c', '\r', '\n', '\\']);
    let starred = spaced.trim_end_matches('*');
    let width = before.len() - starred.len();
    TextRange {
        start: range.start.saturating_sub(width),
        end: range.end,
    }
}

fn is_overriding_method(file: &FileContext<'_>, argument: NodeId) -> bool {
    let function = file
        .ast
        .parent(argument)
        .and_then(|arguments| file.ast.parent(arguments));
    function.is_some_and(|function| {
        enclosing_kind(file, Place::file(function)) == Some(ScopeKind::Class)
            && is_decorated_as(file, function, &["override"])
    })
}

fn class_method_receivers(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_receivers(file, found, Receiver::Class);
}

fn method_receivers(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_receivers(file, found, Receiver::Instance);
}

fn check_receivers(file: &FileContext<'_>, found: &mut Diagnostics, wanted: Receiver) {
    let ast = file.ast;
    let mut metaclasses = HashMap::new();
    for function in ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef]) {
        let Some(first) = first_parameter(ast, function) else {
            continue;
        };
        let NodeKind::Arg(argument) = ast.kind(first) else {
            continue;
        };
        let name = ast.identifier(argument.arg);
        if name == "self" && wanted == Receiver::Instance
            || name == "cls" && wanted == Receiver::Class
            || is_ignored(&name)
        {
            continue;
        }
        let Some((ScopeKind::Class, class)) = enclosing(file, Place::file(function)) else {
            continue;
        };
        if receiver(file, function, class, &mut metaclasses) != Some(wanted) {
            continue;
        }
        let message = match wanted {
            Receiver::Class => "first argument of a class method should be named `cls`",
            Receiver::Instance => "first argument of a method should be named `self`",
        };
        found.push(file, first, message.to_owned());
    }
}

fn first_parameter(ast: &Ast, function: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        ast.kind(function)
    else {
        return None;
    };
    let NodeKind::Arguments(arguments) = ast.kind(*args) else {
        return None;
    };
    let first = ast.list(arguments.posonlyargs).first();
    first.or_else(|| ast.list(arguments.args).first()).copied()
}

fn receiver(
    file: &FileContext<'_>,
    function: NodeId,
    class: NodeId,
    metaclasses: &mut HashMap<u32, Metaclass>,
) -> Option<Receiver> {
    match method_kind(file, function)? {
        MethodKind::Static | MethodKind::New => None,
        MethodKind::Class => Some(Receiver::Class),
        MethodKind::Instance => match *metaclasses
            .entry(class.0)
            .or_insert_with(|| metaclass(file, class))
        {
            Metaclass::Yes => Some(Receiver::Class),
            Metaclass::No => Some(Receiver::Instance),
            Metaclass::Maybe => None,
        },
    }
}

fn named(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    seen_name::qualified_name_when(file, Place::file(node), When::End)
}

fn metaclass(file: &FileContext<'_>, class: NodeId) -> Metaclass {
    let is_derived = class_bases::any_base(file, (class, When::End, Kin::Metaclass), |base, _| {
        is_metaclass(file, base)
    });
    if is_derived {
        return if is_called_first(file, class) {
            Metaclass::Maybe
        } else {
            Metaclass::Yes
        };
    }
    if has_metaclass_constructor(file, class) {
        Metaclass::Maybe
    } else {
        Metaclass::No
    }
}

fn is_metaclass(file: &FileContext<'_>, base: NodeId) -> bool {
    if let Some(call) = call_arguments::call(file.ast, base) {
        return call.args.len() + call.keywords.len() == 1 && is_builtin(file, call.func, "type");
    }
    let subscripted = class_bases::subscripted(file.ast, base);
    if subscripted.0 != base.0 {
        return is_builtin(file, subscripted, "type");
    }
    named(file, base).is_some_and(|name| METACLASSES.iter().any(|path| name.is(path)))
}

fn is_called_first(file: &FileContext<'_>, class: NodeId) -> bool {
    let is_call = |base| call_arguments::call(file.ast, base).is_some();
    let search = (class, When::End, Kin::CalledBase);
    if !class_bases::any_base(file, search, |base, _| is_call(base)) {
        return false;
    }
    let mut is_called = false;
    class_bases::first_base(file, (class, When::End), |base| {
        is_called |= is_call(base);
        is_called || is_metaclass(file, base)
    });
    is_called
}

fn is_builtin(file: &FileContext<'_>, node: NodeId, name: &str) -> bool {
    resolved_names::is_builtin_when(file, (Place::file(node), When::End), name)
}

fn has_metaclass_constructor(file: &FileContext<'_>, class: NodeId) -> bool {
    let ast = file.ast;
    let NodeKind::Stmt(Stmt::ClassDef { bases, body, .. }) = ast.kind(class) else {
        return false;
    };
    bases.len > 0
        && ast.list(*body).iter().any(|statement| {
            let NodeKind::Stmt(Stmt::FunctionDef { name, args, .. }) = ast.kind(*statement) else {
                return false;
            };
            ast.identifier(*name) == "__new__" && is_constructor_signature(file, *args)
        })
}

fn is_constructor_signature(file: &FileContext<'_>, arguments: NodeId) -> bool {
    let ast = file.ast;
    let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
        return false;
    };
    let plain = ast
        .list(arguments.posonlyargs)
        .iter()
        .chain(ast.list(arguments.args));
    let parameters: Vec<NodeId> = plain
        .chain(ast.list(arguments.kwonlyargs))
        .copied()
        .collect();
    arguments.vararg.is_none()
        && arguments.kwarg.is_some()
        && parameters.len() == 4
        && parameters
            .iter()
            .skip(1)
            .zip(["str", "tuple", "dict"])
            .all(|(parameter, wanted)| is_annotated(file, *parameter, wanted))
}

fn is_annotated(file: &FileContext<'_>, parameter: NodeId, wanted: &str) -> bool {
    let NodeKind::Arg(argument) = file.ast.kind(parameter) else {
        return false;
    };
    let Some(annotation) = argument.annotation else {
        return false;
    };
    let base = class_bases::subscripted(file.ast, annotation);
    is_builtin(file, base, wanted)
}
