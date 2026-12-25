use std::collections::{BTreeMap, BTreeSet};
use std::io::ErrorKind;
use std::path::Path;

use seedbed_project::{read_file, read_text};
use seedbed_python::{
    Alias, ExceptHandler, Expr, ExprContext, NodeId, NodeKind, Pattern, TextRange,
};
use seedbed_python_ast::{Ast, Position};

use super::markdown::{Line, Span, lines, spans};
use super::{PYPROJECT, WHOLE_FILE, files_within, name_of, text_of};
use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

const GUIDE_NAMES: [&str; 2] = ["AGENTS.md", "CLAUDE.md"];
const ARCHITECTURE: &str = "docs/architecture.md";

pub(crate) const DOC_PATHS: Rule = Rule {
    name: "doc-paths",
    summary: "a guide names a path or a symbol that does not exist",
    advice: "fix the path or delete the sentence",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

#[derive(Default)]
struct Symbols(BTreeMap<String, Option<BTreeSet<String>>>);

impl Symbols {
    fn has(&mut self, root: &Path, path: &str, symbol: &str) -> bool {
        let known = self
            .0
            .entry(path.to_owned())
            .or_insert_with(|| definitions(root, path));
        known
            .as_ref()
            .is_none_or(|names| names.contains(&symbol.replace("::", ".")))
    }
}

struct Named<'text> {
    path: &'text str,
    symbol: Option<&'text str>,
}

fn check(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let mut symbols = Symbols::default();
    for guide in guides(context, found) {
        let Some(text) = text_of(context, found, &guide) else {
            continue;
        };
        for span in spans(&lines(&text)) {
            check_span(context, found, &mut symbols, (&guide, &span));
        }
    }
    check_headings(context, found);
}

fn guides(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics) -> BTreeSet<String> {
    let mut guides: BTreeSet<String> = files_within(context, found, "")
        .into_iter()
        .filter(|path| GUIDE_NAMES.contains(&name_of(path)))
        .collect();
    for guide in &context.config.guides {
        let missing = read_text(&context.root.join(guide))
            .is_err_and(|error| error.kind() == ErrorKind::NotFound);
        if missing {
            let message = format!("guide `{guide}` does not exist");
            found.push_path(PYPROJECT, WHOLE_FILE, message);
        } else {
            guides.insert(guide.clone());
        }
    }
    guides
}

fn check_span(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
    symbols: &mut Symbols,
    (guide, span): (&str, &Span),
) {
    let Some(named) = named(context.root, &span.text) else {
        return;
    };
    let position = Position {
        line: span.number,
        column: span.column,
    };
    let path = named.path.trim_end_matches('/');
    if !context.root.join(path).exists() {
        found.push_path(guide, position, format!("{path} does not exist"));
        return;
    }
    let Some(symbol) = named.symbol else {
        return;
    };
    if !symbols.has(context.root, path, symbol) {
        found.push_path(guide, position, format!("{path}::{symbol} does not exist"));
    }
}

fn named<'text>(root: &Path, span: &'text str) -> Option<Named<'text>> {
    let (path, rest) = match span.split_once(':') {
        Some((path, rest)) => (path, Some(rest)),
        None => (span, None),
    };
    let is_path = path.chars().all(is_path_character) && !path.ends_with('.');
    let is_suffix = rest.is_none_or(|rest| {
        !rest.is_empty()
            && rest
                .chars()
                .all(|found| is_path_character(found) && found != '/' || found == ':')
    });
    let leaves = path.split('/').any(|part| part == "..");
    if leaves || !is_path || !is_suffix || !starts_in_a_folder(root, path) {
        return None;
    }
    Some(Named {
        path,
        symbol: rest.and_then(|rest| rest.strip_prefix(':')),
    })
}

fn is_path_character(found: char) -> bool {
    found.is_ascii_alphanumeric() || matches!(found, '_' | '.' | '/' | '-')
}

fn starts_in_a_folder(root: &Path, path: &str) -> bool {
    path.split_once('/')
        .is_some_and(|(first, _)| !matches!(first, "" | "." | "..") && root.join(first).is_dir())
}

fn check_headings(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    if !context.root.join(ARCHITECTURE).is_file() {
        return;
    }
    let Some(text) = text_of(context, found, ARCHITECTURE) else {
        return;
    };
    for line in lines(&text) {
        check_heading(context.root, found, line);
    }
}

fn check_heading(root: &Path, found: &mut ProjectDiagnostics, line: Line<'_>) {
    let Some(heading) = line.heading(2) else {
        return;
    };
    let start = line.text.len() - line.text.trim_start_matches('#').trim_start().len();
    let title = without_note(heading.text);
    let end = line.column_of(start + title.len());
    let bare = line.without_code();
    let words = bare.get(start..start + title.len()).unwrap_or_default();
    let mut named_in_title = quoted_paths(root, line, end);
    named_in_title.extend(written_names(line, start, words));
    for (column, name) in named_in_title {
        if starts_in_a_folder(root, &name) && !is_module(root, &name) {
            let position = Position {
                line: line.number,
                column,
            };
            let message = format!("{name} does not exist; fix or delete the section");
            found.push_path(ARCHITECTURE, position, message);
        }
    }
}

fn quoted_paths(root: &Path, line: Line<'_>, end: usize) -> Vec<(usize, String)> {
    spans(&[line])
        .into_iter()
        .filter(|span| span.column < end)
        .filter_map(|span| {
            let path = named(root, &span.text)?.path.to_owned();
            Some((span.column + span.ticks, path))
        })
        .collect()
}

fn written_names(line: Line<'_>, start: usize, title: &str) -> Vec<(usize, String)> {
    pieces(title)
        .into_iter()
        .map(|(offset, piece)| {
            let ticks = piece.len() - piece.trim_start_matches('`').len();
            let column = line.column_of(start + offset + ticks);
            (column, piece.trim_matches('`').to_owned())
        })
        .collect()
}

fn without_note(title: &str) -> &str {
    let Some(inside) = title.strip_suffix(')') else {
        return title;
    };
    let Some((before, note)) = inside.rsplit_once('(') else {
        return title;
    };
    if note.contains(')') {
        return title;
    }
    before.trim_end()
}

fn pieces(title: &str) -> Vec<(usize, &str)> {
    let mut found = Vec::new();
    for listed in title.split(',') {
        for part in listed.split(" and ") {
            let name = part.trim();
            found.push((offset_in(title, name), name));
        }
    }
    found
}

fn offset_in(whole: &str, part: &str) -> usize {
    part.as_ptr().addr() - whole.as_ptr().addr()
}

fn is_module(root: &Path, name: &str) -> bool {
    let target = root.join(name.trim_end_matches('/'));
    let mut module = target.clone().into_os_string();
    module.push(".py");
    target.exists() || Path::new(&module).is_file()
}

fn definitions(root: &Path, path: &str) -> Option<BTreeSet<String>> {
    let extension = Path::new(path).extension()?;
    if extension != "py" && extension != "pyi" {
        return None;
    }
    let ast = Ast::read(read_file(&root.join(path)).ok()?).ok()?;
    let names = ast.nodes().filter_map(|node| defined(&ast, node));
    Some(names.collect())
}

fn defined(ast: &Ast, node: NodeId) -> Option<String> {
    if let Some(name) = ast.dotted_name(node) {
        return Some(name);
    }
    if ast.enclosing_function(node).is_some() {
        return None;
    }
    let name = bound_name(ast, node).or_else(|| captured_name(ast, node))?;
    Some(match ast.enclosing_dotted_name(node) {
        Some(outer) => format!("{outer}.{name}"),
        None => name,
    })
}

fn bound_name(ast: &Ast, node: NodeId) -> Option<String> {
    if let NodeKind::Expr(Expr::Name {
        id,
        ctx: ExprContext::Store,
    }) = ast.kind(node)
    {
        return Some(ast.identifier(*id).into_owned());
    }
    let NodeKind::Alias(Alias { name, asname }) = ast.kind(node) else {
        return None;
    };
    let bound = ast.identifier(asname.unwrap_or(*name));
    bound.split('.').next().map(str::to_owned)
}

fn captured_name(ast: &Ast, node: NodeId) -> Option<String> {
    captured(ast.kind(node)).map(|name| ast.identifier(name).into_owned())
}

fn captured(kind: &NodeKind) -> Option<TextRange> {
    if let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { name, .. }) = kind {
        return *name;
    }
    let NodeKind::Pattern(pattern) = kind else {
        return None;
    };
    match pattern {
        Pattern::MatchAs { name, .. } | Pattern::MatchStar { name } => *name,
        Pattern::MatchMapping { rest, .. } => *rest,
        Pattern::MatchValue { .. }
        | Pattern::MatchSingleton { .. }
        | Pattern::MatchSequence { .. }
        | Pattern::MatchClass { .. }
        | Pattern::MatchOr { .. } => None,
    }
}
