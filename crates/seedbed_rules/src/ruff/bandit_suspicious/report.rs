use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{QualifiedName, Root};

use crate::diagnostic::Diagnostics;
use crate::ruff::bandit_suspicious::usage_of::{Usage, usage_of};
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, own_names, typed_bindings};
use crate::run::FileContext;

pub(super) fn report(file: &FileContext<'_>, found: &mut Diagnostics, usage: Usage, message: &str) {
    let matches = file.shared.suspicious.get_or_init(|| matches_in(file));
    for (_, range) in matches.iter().filter(|(found, _)| *found == usage) {
        found.push_range(&file.place, *range, message.to_owned());
    }
}

fn matches_in(file: &FileContext<'_>) -> Vec<(Usage, TextRange)> {
    let mut matches = Vec::new();
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(usage) = usage_of_call(file, site) else {
            continue;
        };
        if file.semantic.in_type_definition(site.place(site.node)) {
            continue;
        }
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if !is_excused(file, site, call, usage) {
            matches.push((usage, site.range(site.node)));
        }
    }
    match_decorators(file, &mut matches);
    matches
}

fn usage_of_name(name: &QualifiedName) -> Option<Usage> {
    (name.root == Root::Absolute)
        .then(|| usage_of(&name.path))
        .flatten()
}

fn usage_of_call<'file>(file: &FileContext<'file>, site: Site<'file>) -> Option<Usage> {
    usage_of_name(&*own_names::callee(file, site)?)
}

fn match_decorators(file: &FileContext<'_>, matches: &mut Vec<(Usage, TextRange)>) {
    let ast = file.ast;
    for function in ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef]) {
        let NodeKind::Stmt(
            Stmt::FunctionDef { decorator_list, .. }
            | Stmt::AsyncFunctionDef { decorator_list, .. },
        ) = ast.kind(function)
        else {
            continue;
        };
        for decorator in ast.list(*decorator_list) {
            if !matches!(
                ast.kind(*decorator),
                NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
            ) {
                continue;
            }
            let site = sites::written(file, *decorator);
            let name = own_names::name_of(file, site, *decorator);
            let usage = name.as_ref().and_then(usage_of_name);
            if let Some(usage) = usage {
                matches.push((usage, decorator_range(ast, *decorator)));
            }
        }
    }
}

fn decorator_range(ast: &Ast, decorator: NodeId) -> TextRange {
    let range = ast.range(decorator);
    let tokens = ast.tokens();
    let before = tokens.partition_point(|token| token.range.start < range.start);
    let at = tokens
        .iter()
        .take(before)
        .rev()
        .find(|token| matches!(token.kind, TokenKind::At));
    TextRange {
        start: at.map_or(range.start, |token| token.range.start),
        end: range.end,
    }
}

fn is_excused<'file>(
    file: &FileContext<'file>,
    site: Site<'file>,
    call: Call<'file>,
    usage: Usage,
) -> bool {
    match usage {
        Usage::MarkSafe => {
            matches!(call.args, [single] if constant_values::text(site.ast, *single).is_some())
        }
        Usage::UrlOpen => opens_a_web_url(file, site, call),
        Usage::Pickle
        | Usage::Marshal
        | Usage::InsecureHash
        | Usage::InsecureCipher
        | Usage::InsecureCipherMode
        | Usage::Mktemp
        | Usage::Eval
        | Usage::Random
        | Usage::Telnet
        | Usage::CElementTree
        | Usage::ElementTree
        | Usage::ExpatReader
        | Usage::ExpatBuilder
        | Usage::Sax
        | Usage::MiniDom
        | Usage::PullDom
        | Usage::Ftp
        | Usage::UnverifiedContext => false,
    }
}

fn opens_a_web_url<'file>(file: &FileContext<'file>, site: Site<'file>, call: Call<'file>) -> bool {
    let Some(name) = own_names::callee(file, site) else {
        return false;
    };
    let function = name.path.rsplit('.').next().unwrap_or_default();
    let is_request = function == "Request";
    if !is_request && !matches!(function, "urlopen" | "urlretrieve") {
        return false;
    }
    let is_plain = call
        .args
        .iter()
        .all(|arg| !matches!(site.ast.kind(*arg), NodeKind::Expr(Expr::Starred { .. })))
        && call.keywords.iter().all(|keyword| {
            call_arguments::keyword_parts(site.ast, *keyword).is_some_and(|(arg, _)| arg.is_some())
        });
    let Some(url) = call.argument("url", 0).filter(|_| is_plain) else {
        return false;
    };
    if is_request {
        return starts_with_web_scheme(file, site, url);
    }
    let Some(request) = call_arguments::call(site.ast, url) else {
        return starts_with_web_scheme(file, site, url);
    };
    let is_to_request = own_names::name_of(file, site, request.func)
        .is_some_and(|name| name.is("urllib.request.Request"));
    is_to_request
        && request
            .argument("url", 0)
            .is_some_and(|url| starts_with_web_scheme(file, site, url))
}

fn starts_with_web_scheme(file: &FileContext<'_>, site: Site<'_>, url: NodeId) -> bool {
    let is_name = matches!(site.ast.kind(url), NodeKind::Expr(Expr::Name { .. }));
    let bound = is_name
        .then(|| typed_bindings::only_value(file, site.place(url)))
        .flatten();
    match bound {
        Some(value) => has_web_scheme(file.ast, value),
        None => has_web_scheme(site.ast, url),
    }
}

fn has_web_scheme(ast: &Ast, expression: NodeId) -> bool {
    let mut leading = expression;
    while let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Add,
        ..
    }) = ast.kind(leading)
    {
        leading = *left;
    }
    if let NodeKind::Expr(Expr::JoinedStr { values }) = ast.kind(leading) {
        let Some(first) = ast.list(*values).first() else {
            return false;
        };
        leading = *first;
    }
    constant_values::text(ast, leading).is_some_and(|text| {
        let text = text.trim_start();
        text.starts_with("http://") || text.starts_with("https://")
    })
}
