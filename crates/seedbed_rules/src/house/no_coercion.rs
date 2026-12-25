use std::collections::HashSet;

use seedbed_project::Role;
use seedbed_python::{BoolOperator, ExceptHandler, Expr, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::house::expressions::Names;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const UNTYPED: [&str; 3] = ["builtins.object", "typing.Any", "typing_extensions.Any"];
const NUMBERS: [&str; 2] = ["builtins.int", "builtins.float"];
const CONVERTERS: [&str; 3] = ["builtins.str", "builtins.int", "builtins.float"];
const REFUSALS: [&str; 2] = ["builtins.ValueError", "builtins.TypeError"];
const ISINSTANCE: [&str; 1] = ["builtins.isinstance"];
const ENVIRON: &str = "environ";
const FIX: &str = "parse the value once where it enters (decision 0022) and take the typed result";

pub(crate) const NO_COERCION: Rule = Rule {
    name: "no-coercion",
    summary: "a value whose type the code works out or converts with a fallback",
    advice: "a function states the type it takes; unknown data is parsed once where it enters",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

struct Holding {
    isinstance: HashSet<u32>,
    numbers: HashSet<u32>,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let names = Names::new(file);
    let holding = holding(file.ast, &names);
    for node in file.ast.of_kinds(&[
        NodeType::Arg,
        NodeType::Try,
        NodeType::TryStar,
        NodeType::IfExp,
        NodeType::Call,
    ]) {
        if let Some(message) = fault(file.ast, &names, &holding, node) {
            names.report(Place::file(node), message, found);
        }
    }
}

fn holding(ast: &Ast, names: &Names<'_>) -> Holding {
    let mut holding = Holding {
        isinstance: HashSet::new(),
        numbers: HashSet::new(),
    };
    for node in ast.of_kind(NodeType::Call) {
        if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) {
            if names.may_name(Place::file(*func), &ISINSTANCE) {
                mark(ast, node, &mut holding.isinstance);
            }
            if names.may_name(Place::file(*func), &NUMBERS) {
                mark(ast, node, &mut holding.numbers);
            }
        }
    }
    holding
}

fn mark(ast: &Ast, node: NodeId, marked: &mut HashSet<u32>) {
    let mut next = Some(node);
    while let Some(current) = next.filter(|current| marked.insert(current.0)) {
        next = ast.parent(current);
    }
}

fn fault(ast: &Ast, names: &Names<'_>, holding: &Holding, node: NodeId) -> Option<String> {
    let message = match ast.kind(node) {
        NodeKind::Arg(arg) => {
            let annotation = Place::file(arg.annotation?);
            if !is_untyped(names, annotation) {
                return None;
            }
            let name = ast.identifier(arg.arg);
            return Some(format!(
                "parameter {name} is annotated object or Any, so the function works out its type; {FIX}"
            ));
        }
        NodeKind::Stmt(Stmt::Try { body, handlers, .. } | Stmt::TryStar { body, handlers, .. }) => {
            let converts = ast
                .list(*body)
                .iter()
                .any(|statement| holding.numbers.contains(&statement.0));
            let refuses = ast
                .list(*handlers)
                .iter()
                .any(|handler| refuses(ast, names, *handler));
            (converts && refuses).then_some(
                "int() or float() under except ValueError/TypeError converts with a fallback",
            )?
        }
        NodeKind::Expr(Expr::IfExp { test, body, orelse }) => {
            let (asked, fallback) = narrowed(ast, *test, *body, *orelse);
            (holding.isinstance.contains(&asked.0) && is_empty(ast, fallback))
                .then_some("isinstance(...) picks between the value and an empty fallback")?
        }
        NodeKind::Expr(Expr::Call { func, args, .. }) => {
            if !names.may_name(Place::file(*func), &CONVERTERS) {
                return None;
            }
            conversion(ast, ast.list(*args))?
        }
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => return None,
    };
    Some(format!("{message}; {FIX}"))
}

fn narrowed(ast: &Ast, test: NodeId, body: NodeId, orelse: NodeId) -> (NodeId, NodeId) {
    if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::Not,
        operand,
    }) = ast.kind(test)
    {
        return (*operand, body);
    }
    (test, orelse)
}

fn is_untyped(names: &Names<'_>, annotation: Place) -> bool {
    names
        .members(annotation)
        .into_iter()
        .any(|member| names.may_name(member, &UNTYPED))
}

fn refuses(ast: &Ast, names: &Names<'_>, handler: NodeId) -> bool {
    let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler {
        type_: Some(kind), ..
    }) = ast.kind(handler)
    else {
        return false;
    };
    let mut waiting = vec![*kind];
    while let Some(node) = waiting.pop() {
        let is_name = matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. }));
        if is_name && names.may_name(Place::file(node), &REFUSALS) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn is_empty(ast: &Ast, node: NodeId) -> bool {
    if let NodeKind::Expr(
        Expr::List { .. } | Expr::Tuple { .. } | Expr::Set { .. } | Expr::Dict { .. },
    ) = ast.kind(node)
    {
        return ast.children(node).next().is_none();
    }
    ast.constant(node).is_some_and(|value| is_falsy(&value))
}

fn is_falsy(value: &Constant<'_>) -> bool {
    match value {
        Constant::Text(text) => text.is_empty(),
        Constant::Bytes(bytes) => bytes.is_empty(),
        Constant::Integer(integer) => integer.small() == Some(0),
        Constant::Float(number) | Constant::Imaginary(number) => number.to_bits() == 0,
        Constant::Bool(truth) => !truth,
        Constant::None => true,
        Constant::Ellipsis => false,
    }
}

fn conversion(ast: &Ast, args: &[NodeId]) -> Option<&'static str> {
    let argument = *args.first()?;
    if let NodeKind::Expr(Expr::BoolOp {
        op: BoolOperator::Or,
        values,
    }) = ast.kind(argument)
    {
        let last = *ast.list(*values).last()?;
        let constant = matches!(ast.kind(last), NodeKind::Expr(Expr::Constant { .. }));
        return (args.len() == 1 && constant)
            .then_some("str(), int() or float() of `x or <constant>` converts with a default");
    }
    let source = keyed_source(ast, argument)?;
    (!is_environ(ast, source)).then_some(
        "str(), int() or float() of a keyed read (`x[\"key\"]`, `x.get(\"key\")`) works out the type of a value nobody parsed",
    )
}

fn is_key(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.constant(node), Some(Constant::Text(_)))
}

fn keyed_source(ast: &Ast, node: NodeId) -> Option<NodeId> {
    if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(node) {
        return is_key(ast, *slice).then_some(*value);
    }
    let NodeKind::Expr(Expr::Call { func, args, .. }) = ast.kind(node) else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return None;
    };
    let keyed = ast.identifier(*attr) == "get"
        && ast
            .list(*args)
            .first()
            .is_some_and(|first| is_key(ast, *first));
    keyed.then_some(*value)
}

fn is_environ(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. })
            if ast.identifier(*name) == ENVIRON
    )
}
