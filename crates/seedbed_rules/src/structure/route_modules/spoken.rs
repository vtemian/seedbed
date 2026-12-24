use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Ast, Constant};
use seedbed_python_semantic::Place;

use super::Module;
use super::calls::Calls;
use crate::run::FileContext;

const FIRST_ERROR: u64 = 400;
const HEADERS: &str = "headers";
const MESSAGE_KEYS: [&str; 3] = ["detail", "error", "message"];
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

struct Arguments<'ast> {
    positional: &'ast [NodeId],
    named: Vec<(&'ast str, NodeId)>,
}

impl Arguments<'_> {
    fn find(&self, at: usize, name: &str) -> Option<NodeId> {
        let named = self.named.iter().find(|(given, _)| *given == name);
        named
            .map(|(_, value)| *value)
            .or_else(|| self.positional.get(at).copied())
    }

    fn all(&self) -> Vec<NodeId> {
        let named = self.named.iter().filter(|(name, _)| *name != HEADERS);
        let named = named.map(|(_, value)| *value);
        self.positional.iter().copied().chain(named).collect()
    }
}

pub(super) fn literals(module: &Module<'_, '_>, calls: &Calls) -> Vec<NodeId> {
    let ast = module.file.ast;
    let mut found = Vec::new();
    for node in ast.nodes() {
        let Some(arguments) = arguments(ast, node) else {
            continue;
        };
        let messages = messages(module, calls, node, &arguments);
        found.extend(messages.into_iter().filter(|value| is_literal(ast, *value)));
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
        Some((ast.text(keyword.arg?), keyword.value))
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
) -> Vec<NodeId> {
    let call = (module.id, node.0);
    if calls.exceptions.contains(&call) {
        return arguments.find(1, "detail").into_iter().collect();
    }
    if calls.errors.contains(&call) || is_raised(module.file.ast, node) {
        return arguments.all();
    }
    let is_error = calls.responses.contains(&call)
        && arguments
            .find(1, "status_code")
            .is_some_and(|status| is_error_status(module.file, status));
    let content = arguments.find(0, "content").filter(|_| is_error);
    content.into_iter().collect()
}

fn is_raised(ast: &Ast, node: NodeId) -> bool {
    let parent = ast.parent(node).map(|parent| ast.kind(parent));
    matches!(parent, Some(NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. })) if exc.0 == node.0)
}

fn is_error_status(file: &FileContext<'_>, status: NodeId) -> bool {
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

fn is_literal(ast: &Ast, message: NodeId) -> bool {
    let mut waiting = vec![message];
    while let Some(node) = waiting.pop() {
        if let Some(Constant::Text(text)) = ast.constant(node)
            && !text.is_empty()
        {
            return true;
        }
        let NodeKind::Expr(expression) = ast.kind(node) else {
            continue;
        };
        if matches!(expression, Expr::JoinedStr { .. }) {
            return true;
        }
        waiting.extend(parts(ast, expression));
    }
    false
}

fn parts(ast: &Ast, expression: &Expr) -> Vec<NodeId> {
    if let Expr::BinOp {
        left,
        op: Operator::Add | Operator::Mod,
        right,
    } = expression
    {
        return vec![*left, *right];
    }
    if let Expr::IfExp { body, orelse, .. } = expression {
        return vec![*body, *orelse];
    }
    if let Expr::BoolOp { values, .. } = expression {
        return ast.list(*values).to_vec();
    }
    if let Expr::NamedExpr { value, .. } = expression {
        return vec![*value];
    }
    if let Expr::Dict { keys, values } = expression {
        let entries = ast.optional_list(*keys).iter().zip(ast.list(*values));
        let entries = entries.filter(|(key, _)| key.is_some_and(|key| is_message_key(ast, key)));
        return entries.map(|(_, value)| *value).collect();
    }
    let Expr::Call { func, .. } = expression else {
        return Vec::new();
    };
    if let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func)
        && ast.text(*attr) == "format"
    {
        return vec![*value];
    }
    Vec::new()
}

fn is_message_key(ast: &Ast, key: NodeId) -> bool {
    matches!(ast.constant(key), Some(Constant::Text(text)) if MESSAGE_KEYS.contains(&text.as_ref()))
}
