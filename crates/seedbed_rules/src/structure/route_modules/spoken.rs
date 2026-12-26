use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::Place;
use std::borrow::Cow;

use super::Module;
use super::calls::Calls;
use crate::run::FileContext;

const FIRST_ERROR: u64 = 400;
const HEADERS: &str = "headers";
const DICT: &str = "builtins.dict";
const MESSAGE_KEYS: [&str; 11] = [
    "description",
    "detail",
    "details",
    "error",
    "errors",
    "message",
    "messages",
    "msg",
    "reason",
    "text",
    "title",
];
const STATUS_MODULES: [&str; 2] = ["fastapi.status.HTTP_", "starlette.status.HTTP_"];
const STATUS_ENUM: &str = "http.HTTPStatus.";
const NOT_ERRORS: [&str; 22] = [
    "ACCEPTED",
    "ALREADY_REPORTED",
    "CONTINUE",
    "CREATED",
    "EARLY_HINTS",
    "FOUND",
    "IM_USED",
    "MOVED_PERMANENTLY",
    "MULTIPLE_CHOICES",
    "MULTI_STATUS",
    "NON_AUTHORITATIVE_INFORMATION",
    "NOT_MODIFIED",
    "NO_CONTENT",
    "OK",
    "PARTIAL_CONTENT",
    "PERMANENT_REDIRECT",
    "PROCESSING",
    "RESET_CONTENT",
    "SEE_OTHER",
    "SWITCHING_PROTOCOLS",
    "TEMPORARY_REDIRECT",
    "USE_PROXY",
];

#[derive(Clone, Copy)]
struct Reached {
    node: NodeId,
    is_spoken: bool,
}

impl Reached {
    fn spoken(node: NodeId) -> Self {
        Self {
            node,
            is_spoken: true,
        }
    }

    fn with(self, node: NodeId) -> Self {
        Self { node, ..self }
    }
}

struct Arguments<'ast> {
    positional: &'ast [NodeId],
    named: Vec<(Cow<'ast, str>, NodeId)>,
}

impl Arguments<'_> {
    fn find(&self, at: usize, name: &str) -> Option<NodeId> {
        let named = self.named.iter().find(|(given, _)| *given == name);
        named
            .map(|(_, value)| *value)
            .or_else(|| self.positional.get(at).copied())
    }

    fn all(&self, ast: &Ast) -> Vec<Reached> {
        let positional = self.positional.iter().copied().map(Reached::spoken);
        let named = self.named.iter().filter(|(name, _)| *name != HEADERS);
        let named = named.map(|(name, value)| Reached {
            node: *value,
            is_spoken: MESSAGE_KEYS.contains(&&**name) || !is_collection(ast, *value),
        });
        positional.chain(named).collect()
    }
}

pub(super) fn literals(module: &Module<'_, '_>, calls: &Calls) -> Vec<NodeId> {
    let ast = module.file.ast;
    let mut found = Vec::new();
    for node in ast.of_kind(NodeType::Call) {
        let Some(arguments) = arguments(ast, node) else {
            continue;
        };
        let messages = messages(module, calls, node, &arguments);
        let literal = messages
            .into_iter()
            .filter(|message| is_literal(module.file, *message));
        found.extend(literal.map(|message| message.node));
    }
    found
}

fn arguments(ast: &Ast, node: NodeId) -> Option<Arguments<'_>> {
    let NodeKind::Expr(Expr::Call { args, keywords, .. }) = ast.kind(node) else {
        return None;
    };
    let keywords = ast.list(*keywords).iter();
    let named = keywords.filter_map(|keyword| {
        let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
            return None;
        };
        Some((ast.identifier(keyword.arg?), keyword.value))
    });
    Some(Arguments {
        positional: ast.list(*args),
        named: named.collect(),
    })
}

fn messages(
    module: &Module<'_, '_>,
    calls: &Calls,
    node: NodeId,
    arguments: &Arguments<'_>,
) -> Vec<Reached> {
    let call = (module.id, node.0);
    if calls.exceptions.contains(&call) {
        let detail = arguments.find(1, "detail").map(Reached::spoken);
        return detail.into_iter().collect();
    }
    if calls.errors.contains(&call) || is_raised(module.file.ast, node) {
        return arguments.all(module.file.ast);
    }
    let is_error = calls.responses.contains(&call)
        && arguments
            .find(1, "status_code")
            .is_some_and(|status| is_error_status(module.file, status));
    let content = arguments.find(0, "content").filter(|_| is_error);
    content.map(Reached::spoken).into_iter().collect()
}

fn is_raised(ast: &Ast, node: NodeId) -> bool {
    let parent = ast.parent(node).map(|parent| ast.kind(parent));
    matches!(parent, Some(NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. })) if exc.0 == node.0)
}

fn is_error_status(file: &FileContext<'_>, status: NodeId) -> bool {
    let mut waiting = vec![status];
    while let Some(status) = waiting.pop() {
        if let NodeKind::Expr(Expr::IfExp { body, orelse, .. }) = file.ast.kind(status) {
            waiting.extend([*body, *orelse]);
            continue;
        }
        if is_error_code(file, status) {
            return true;
        }
    }
    false
}

fn is_error_code(file: &FileContext<'_>, status: NodeId) -> bool {
    let ast = file.ast;
    if let Some(Constant::Integer(code)) = ast.constant(status) {
        return code.small().is_none_or(|code| code >= FIRST_ERROR);
    }
    let names = file.semantic.qualified_names(ast, Place::file(status));
    names.iter().any(|name| {
        let path = name.path.as_str();
        let code = STATUS_MODULES
            .iter()
            .find_map(|module| path.strip_prefix(module));
        if let Some(code) = code {
            return code.starts_with(['4', '5']);
        }
        path.strip_prefix(STATUS_ENUM).is_some_and(|member| {
            let member = member.strip_suffix(".value").unwrap_or(member);
            !NOT_ERRORS.contains(&member)
        })
    })
}

fn is_literal(file: &FileContext<'_>, message: Reached) -> bool {
    let ast = file.ast;
    let mut waiting = vec![message];
    while let Some(reached) = waiting.pop() {
        if reached.is_spoken && is_text(ast, reached.node) {
            return true;
        }
        if let NodeKind::Expr(expression) = ast.kind(reached.node) {
            waiting.extend(parts(file, reached, expression));
        }
    }
    false
}

fn is_text(ast: &Ast, node: NodeId) -> bool {
    if let Some(Constant::Text(text)) = ast.constant(node) {
        return !text.is_empty();
    }
    matches!(ast.kind(node), NodeKind::Expr(Expr::JoinedStr { .. }))
}

fn is_collection(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::List { .. }
                | Expr::Tuple { .. }
                | Expr::Set { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::GeneratorExp { .. }
        )
    )
}

fn parts(file: &FileContext<'_>, reached: Reached, expression: &Expr) -> Vec<Reached> {
    let ast = file.ast;
    let same = |nodes: &[NodeId]| nodes.iter().map(|node| reached.with(*node)).collect();
    if let Expr::BinOp {
        left,
        op: Operator::Add | Operator::Mod,
        right,
    } = expression
    {
        return same(&[*left, *right]);
    }
    if let Expr::IfExp { body, orelse, .. } = expression {
        return same(&[*body, *orelse]);
    }
    if let Expr::BoolOp { values, .. } = expression {
        return same(ast.list(*values));
    }
    if let Expr::NamedExpr { value, .. } | Expr::Starred { value, .. } = expression {
        return same(&[*value]);
    }
    if let Expr::List { elts, .. } | Expr::Tuple { elts, .. } | Expr::Set { elts } = expression {
        return same(ast.list(*elts));
    }
    if let Expr::ListComp { elt, .. } | Expr::SetComp { elt, .. } | Expr::GeneratorExp { elt, .. } =
        expression
    {
        return same(&[*elt]);
    }
    if let Expr::DictComp { value, .. } = expression {
        return vec![Reached {
            node: *value,
            is_spoken: false,
        }];
    }
    if let Expr::Dict { keys, values } = expression {
        let entries = ast.optional_list(*keys).iter().zip(ast.list(*values));
        let entries = entries.map(|(key, value)| Reached {
            node: *value,
            is_spoken: key.map_or(reached.is_spoken, |key| is_message_key(ast, key)),
        });
        return entries.collect();
    }
    if let Expr::Call { func, .. } = expression {
        return called(file, reached, *func);
    }
    Vec::new()
}

fn called(file: &FileContext<'_>, reached: Reached, func: NodeId) -> Vec<Reached> {
    let ast = file.ast;
    let Some(arguments) = arguments(ast, reached.node) else {
        return Vec::new();
    };
    if let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(func) {
        return match &*ast.identifier(*attr) {
            "format" => vec![reached.with(*value)],
            "join" if arguments.positional.len() == 1 => {
                vec![reached.with(arguments.positional[0])]
            }
            _ => Vec::new(),
        };
    }
    let name = file.semantic.qualified_name(ast, Place::file(func));
    if !name.is_some_and(|name| name.is(DICT)) {
        return Vec::new();
    }
    let positional = arguments.positional.iter().map(|node| Reached {
        node: *node,
        is_spoken: false,
    });
    let named = arguments.named.iter().map(|(name, value)| Reached {
        node: *value,
        is_spoken: MESSAGE_KEYS.contains(&&**name),
    });
    positional.chain(named).collect()
}

fn is_message_key(ast: &Ast, key: NodeId) -> bool {
    matches!(ast.constant(key), Some(Constant::Text(text)) if MESSAGE_KEYS.contains(&text.as_ref()))
}
