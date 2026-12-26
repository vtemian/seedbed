use seedbed_project::Role;
use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, TextRange, TokenKind};
use seedbed_python_ast::{Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::annotation_context;
use crate::ruff::call_arguments;
use crate::ruff::seen_name;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const HARDCODED_BIND_ALL_INTERFACES: Rule = Rule {
    name: "hardcoded-bind-all-interfaces",
    summary: "the address 0.0.0.0 written in code",
    advice: "bind to a specific interface or read the address from configuration",
    origin: Origin::Ruff("S104"),
    exempt_roles: &[],
    check: Check::File(check_bind_all),
};

pub(super) const HARDCODED_TEMP_FILE: Rule = Rule {
    name: "hardcoded-temp-file",
    summary: "a temporary file path written in code",
    advice: "use the tempfile module",
    origin: Origin::Ruff("S108"),
    exempt_roles: &[Role::Test],
    check: Check::File(check_temp_file),
};

const TEMPORARY_FOLDERS: [&str; 3] = ["/tmp", "/var/tmp", "/dev/shm"];

#[derive(Clone, Copy)]
struct Literal<'text> {
    expression: NodeId,
    text: &'text str,
    range: TextRange,
}

fn check_bind_all(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        let may_match = |source: &str| source.contains(['0', '\\']);
        for_each_literal(file, tree, may_match, |literal| {
            if literal.text == "0.0.0.0" {
                let message = "possible binding to all interfaces".to_owned();
                found.push_range(&file.place, literal.range, message);
            }
        });
    }
}

fn check_temp_file(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        let may_match = |source: &str| source.contains(['/', '\\']);
        for_each_literal(file, tree, may_match, |literal| {
            let is_temporary = TEMPORARY_FOLDERS
                .iter()
                .any(|folder| literal.text.starts_with(folder));
            if is_temporary && !is_given_to_tempfile(file, tree, literal.expression) {
                let message = format!(
                    "probable insecure usage of temporary file or directory: \"{}\"",
                    literal.text.escape_debug()
                );
                found.push_range(&file.place, literal.range, message);
            }
        });
    }
}

fn is_given_to_tempfile(file: &FileContext<'_>, tree: Tree<'_>, expression: NodeId) -> bool {
    let ast = tree.ast;
    let mut parent = ast.parent(expression);
    if let Some(keyword) = parent
        && matches!(ast.kind(keyword), NodeKind::Keyword(_))
    {
        parent = ast.parent(keyword);
    }
    parent
        .and_then(|call| {
            seen_name::qualified_name(file, tree.place(call_arguments::call(tree.ast, call)?.func))
        })
        .is_some_and(|name| name.is("tempfile") || name.path.starts_with("tempfile."))
}

fn for_each_literal<M: Fn(&str) -> bool, V: FnMut(Literal<'_>)>(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    may_match: M,
    mut visit: V,
) {
    let is_written = std::ptr::eq(tree.ast, file.ast);
    let ast = tree.ast;
    for node in ast.of_kinds(&[NodeType::Constant, NodeType::JoinedStr]) {
        if ast.field(node) == Some(Field::FormatSpec) || !may_match(ast.text(ast.range(node))) {
            continue;
        }
        if let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node)
            && matches!(value.kind, LiteralKind::Str)
            && !is_piece(tree, node)
            && !(is_written && annotation_context::is_unread_string_annotation(file, node))
        {
            let text = ast.literal_text(value.range);
            visit(Literal {
                expression: node,
                text: &text,
                range: tree.range(node),
            });
        }
        if let NodeKind::Expr(Expr::JoinedStr { .. }) = ast.kind(node) {
            for_each_part(tree, node, &mut visit);
        }
    }
}

fn is_piece(tree: Tree<'_>, node: NodeId) -> bool {
    tree.ast.parent(node).is_some_and(|parent| {
        matches!(
            tree.ast.kind(parent),
            NodeKind::Expr(Expr::JoinedStr { .. } | Expr::TemplateStr { .. })
        )
    })
}

fn for_each_part<V: FnMut(Literal<'_>)>(tree: Tree<'_>, node: NodeId, visit: &mut V) {
    let ast = tree.ast;
    let range = ast.range(node);
    let is_in_place = tree.range(node).start == range.start;
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let (mut strings, mut braces) = (0_usize, 0_usize);
    for token in tokens.iter().skip(first) {
        if token.range.start >= range.end {
            break;
        }
        let kind = token.kind;
        if matches!(kind, TokenKind::FstringStart) {
            strings += 1;
        } else if matches!(kind, TokenKind::FstringEnd) {
            strings = strings.saturating_sub(1);
        } else if matches!(kind, TokenKind::Lbrace) {
            braces += 1;
        } else if matches!(kind, TokenKind::Rbrace) {
            braces = braces.saturating_sub(1);
        }
        let is_part = matches!(kind, TokenKind::String) && strings == 0
            || matches!(kind, TokenKind::FstringMiddle) && strings == 1 && braces == 0;
        if is_part && !is_bytes(ast.text(token.range)) {
            let text = ast.literal_text(token.range);
            visit(Literal {
                expression: node,
                text: &text,
                range: if is_in_place {
                    token.range
                } else {
                    tree.range(node)
                },
            });
        }
    }
}

fn is_bytes(token: &str) -> bool {
    let prefix = token.split(['\'', '"']).next().unwrap_or_default();
    token.starts_with(|character: char| character.is_ascii_alphabetic())
        && prefix.contains(['b', 'B'])
}
