use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, TextRange, TokenKind, UnaryOperator};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, immutability, resolved_names, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DECIMAL_FLOAT: Rule = Rule {
    name: "decimal-from-float-literal",
    summary: "a Decimal made from a float literal",
    advice: "pass the digits as a string",
    origin: Origin::Ruff("RUF032"),
    exempt_roles: &[],
    check: Check::File(check_decimal),
};

pub(super) const DEFAULT_FACTORY: Rule = Rule {
    name: "default-factory-kwarg",
    summary: "default_factory passed to defaultdict by keyword",
    advice: "pass the factory as the first positional argument",
    origin: Origin::Ruff("RUF026"),
    exempt_roles: &[],
    check: Check::File(check_default_factory),
};

pub(super) const MAP_INT_VERSION: Rule = Rule {
    name: "map-int-version-parsing",
    summary: "__version__ parsed with map(int, ...)",
    advice: "use a version parser such as packaging.version",
    origin: Origin::Ruff("RUF048"),
    exempt_roles: &[],
    check: Check::File(check_map_version),
};

pub(super) const MUTABLE_FROMKEYS: Rule = Rule {
    name: "mutable-fromkeys-value",
    summary: "one mutable object shared by every key of dict.fromkeys",
    advice: "use a dict comprehension",
    origin: Origin::Ruff("RUF024"),
    exempt_roles: &[],
    check: Check::File(check_fromkeys),
};

pub(super) const RAISES_PATTERN: Rule = Rule {
    name: "pytest-raises-ambiguous-pattern",
    summary: "a pytest.raises match pattern with unescaped metacharacters",
    advice: "write a raw string or escape the text",
    origin: Origin::Ruff("RUF043"),
    exempt_roles: &[],
    check: Check::File(check_raises_pattern),
};

pub(super) const EMPTY_DEQUE: Rule = Rule {
    name: "unnecessary-empty-iterable-within-deque-call",
    summary: "an empty iterable passed to deque",
    advice: "call deque without it",
    origin: Origin::Ruff("RUF037"),
    exempt_roles: &[],
    check: Check::File(check_deque),
};

fn calls<'file>(file: &FileContext<'file>) -> impl Iterator<Item = (Site<'file>, Call<'file>)> {
    sites::of_kind(file, NodeType::Call)
        .filter_map(|site| Some((site, call_arguments::call(site.ast, site.node)?)))
}

fn report(file: &FileContext<'_>, found: &mut Diagnostics, range: TextRange, message: &str) {
    found.push_range(&file.place, range, message.to_owned());
}

fn check_decimal(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        let Some(argument) = call.args.first() else {
            continue;
        };
        if is_float_literal(site.ast, *argument) && seen_name::calls(file, site, "decimal.Decimal")
        {
            let range = site.range(*argument);
            report(
                file,
                found,
                range,
                "`Decimal()` called with a float literal",
            );
        }
    }
}

fn is_float_literal(ast: &Ast, node: NodeId) -> bool {
    let mut node = node;
    while let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::UAdd | UnaryOperator::USub,
        operand,
    }) = ast.kind(node)
    {
        node = *operand;
    }
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Float)
    )
}

fn check_default_factory(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        if !call.args.is_empty() {
            continue;
        }
        let Some((_, value)) = call.keyword("default_factory") else {
            continue;
        };
        if !is_non_callable(site.ast, value)
            && seen_name::calls(file, site, "collections.defaultdict")
        {
            let range = site.range(site.node);
            report(
                file,
                found,
                range,
                "`default_factory` is a keyword argument",
            );
        }
    }
}

fn is_non_callable(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::Constant { .. }
                | Expr::List { .. }
                | Expr::Dict { .. }
                | Expr::Set { .. }
                | Expr::Tuple { .. }
                | Expr::Slice { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::DictComp { .. }
                | Expr::GeneratorExp { .. }
                | Expr::JoinedStr { .. }
                | Expr::TemplateStr { .. }
        )
    )
}

fn check_map_version(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        let ([first, second], []) = (call.args, call.keywords) else {
            continue;
        };
        if is_version_split(site.ast, *second)
            && resolved_names::is_builtin_named(file, site.place(call.func), "map")
            && resolved_names::is_builtin_named(file, site.place(*first), "int")
        {
            let range = site.range(site.node);
            report(
                file,
                found,
                range,
                "`__version__` parsed with `map(int, ...)`",
            );
        }
    }
}

fn is_version_split(ast: &Ast, node: NodeId) -> bool {
    let Some(call) = call_arguments::call(ast, node) else {
        return false;
    };
    if call.args.len() + call.keywords.len() != 1 {
        return false;
    }
    let is_dot = call
        .argument("sep", 0)
        .and_then(|sep| constant_values::text(ast, sep))
        .is_some_and(|sep| sep == ".");
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
        return false;
    };
    is_dot && ast.identifier(*attr) == "split" && is_dunder_version(ast, *value)
}

fn is_dunder_version(ast: &Ast, node: NodeId) -> bool {
    let kind = ast.kind(node);
    let written = if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        *id
    } else if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind {
        *attr
    } else {
        return false;
    };
    ast.identifier(written) == "__version__"
}

fn check_fromkeys(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
            continue;
        };
        let [_, shared] = call.args else {
            continue;
        };
        if site.ast.identifier(*attr) == "fromkeys"
            && resolved_names::is_builtin_named(file, site.place(*value), "dict")
            && is_mutable(file, site, *shared)
        {
            let range = site.range(site.node);
            report(
                file,
                found,
                range,
                "mutable value passed to `dict.fromkeys`",
            );
        }
    }
}

fn is_mutable(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    let kind = site.ast.kind(node);
    if let NodeKind::Expr(Expr::Call { func, .. }) = kind {
        return is_mutable_call(file, site, *func);
    }
    matches!(
        kind,
        NodeKind::Expr(
            Expr::List { .. }
                | Expr::Dict { .. }
                | Expr::Set { .. }
                | Expr::ListComp { .. }
                | Expr::DictComp { .. }
                | Expr::SetComp { .. }
        )
    )
}

fn is_mutable_call(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    let func = if let NodeKind::Expr(Expr::Subscript { value, .. }) = site.ast.kind(func) {
        *value
    } else {
        func
    };
    seen_name::qualified_name(file, site.place(func))
        .is_some_and(|name| immutability::is_mutable_path(&name))
}

fn check_raises_pattern(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        let Some((_, value)) = call.keyword("match") else {
            continue;
        };
        let Some(pattern) = constant_values::text(site.ast, value) else {
            continue;
        };
        if has_metacharacters(&pattern)
            && !is_raw(site.ast, value)
            && seen_name::calls(file, site, "pytest.raises")
        {
            let range = site.range(value);
            report(file, found, range, "pattern with unescaped metacharacters");
        }
    }
}

fn has_metacharacters(pattern: &str) -> bool {
    let mut characters = pattern.chars();
    while let Some(character) = characters.next() {
        if character == '\\' {
            if characters
                .next()
                .is_some_and(|next| "AbBdDsSwWzZ".contains(next))
            {
                return true;
            }
        } else if ".^$*+?{[|()".contains(character) {
            return true;
        }
    }
    false
}

fn is_raw(ast: &Ast, node: NodeId) -> bool {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    tokens
        .iter()
        .skip(first)
        .take_while(|token| token.range.start < range.end)
        .filter(|token| token.kind == TokenKind::String)
        .any(|token| {
            let text = ast.text(token.range);
            let prefix = text.split(['\'', '"']).next().unwrap_or_default();
            prefix.contains(['r', 'R'])
        })
}

fn check_deque(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        if call.args.len() + call.keywords.len() > 2 {
            continue;
        }
        let Some(iterable) = call.argument("iterable", 0) else {
            continue;
        };
        if is_empty_iterable(file, site, iterable)
            && seen_name::calls(file, site, "collections.deque")
        {
            let range = site.range(site.node);
            report(
                file,
                found,
                range,
                "unnecessary empty iterable within a deque call",
            );
        }
    }
}

fn is_empty_iterable(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    let ast = site.ast;
    let kind = ast.kind(node);
    if let NodeKind::Expr(Expr::Dict { values, .. }) = kind {
        return ast.list(*values).is_empty();
    }
    if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = kind {
        return ast.list(*elts).is_empty();
    }
    if let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = kind
    {
        return ast.list(*args).is_empty()
            && ast.list(*keywords).is_empty()
            && ["set", "list", "dict", "tuple"]
                .iter()
                .any(|name| resolved_names::is_builtin_named(file, site.place(*func), name));
    }
    if let NodeKind::Expr(Expr::TemplateStr { values }) = kind {
        return ast
            .list(*values)
            .iter()
            .all(|value| is_empty_text(ast, *value));
    }
    if matches!(kind, NodeKind::Expr(Expr::JoinedStr { .. })) {
        return is_empty_string(ast, node);
    }
    match ast.constant(node) {
        Some(Constant::Text(text)) => text.is_empty(),
        Some(Constant::Bytes(bytes)) => bytes.is_empty(),
        Some(
            Constant::Integer(_)
            | Constant::Float(_)
            | Constant::Imaginary(_)
            | Constant::Bool(_)
            | Constant::None
            | Constant::Ellipsis,
        )
        | None => false,
    }
}

fn is_empty_text(ast: &Ast, node: NodeId) -> bool {
    constant_values::text(ast, node).is_some_and(|text| text.is_empty())
}

fn is_empty_string(ast: &Ast, node: NodeId) -> bool {
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if let NodeKind::Expr(Expr::JoinedStr { values }) = kind {
            waiting.extend_from_slice(ast.list(*values));
        } else if let NodeKind::Expr(Expr::FormattedValue {
            value,
            conversion,
            format_spec: None,
        }) = kind
            && *conversion == u32::MAX
        {
            waiting.push(*value);
        } else if !is_empty_text(ast, node) {
            return false;
        }
    }
    true
}
