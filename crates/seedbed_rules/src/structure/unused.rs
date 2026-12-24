mod declarative;
mod exemptions;

use std::collections::HashSet;

use seedbed_project::{Unread, UnreadKind};
use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::Ast;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

use exemptions::Exemptions;

pub(crate) const UNUSED: Rule = Rule {
    name: "unused",
    summary: "a name that is bound and read nowhere in the project",
    advice: "delete it, or allow it with what reads it as the reason",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

pub(crate) const UNEXEMPTED: Rule = UNUSED.checked_by(Check::Project(check_every_name));

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let exemptions = Exemptions::new(project);
    let unread = project.index.unread().iter();
    report(project, unread.filter(|one| !exemptions.hold(one)), found);
}

fn check_every_name(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    report(project, project.index.unread().iter(), found);
}

fn report<'index, I: Iterator<Item = &'index Unread>>(
    project: &ProjectContext<'_>,
    unread: I,
    found: &mut ProjectDiagnostics,
) {
    let mut seen = HashSet::new();
    for one in unread {
        let file = &project.files[one.file.at()];
        let range = shown(file.ast, one);
        let line = file.place.lines.position(range.start).line;
        if !seen.insert((one.file, one.kind, &one.name, line)) {
            continue;
        }
        let subject = match file.ast.enclosing_dotted_name(one.node) {
            Some(outer) => format!("{outer}.{}", one.name),
            None => one.name.clone(),
        };
        let message = format!("unused {} '{}'", kind_name(one.kind), one.name);
        found.push_range_named(&file.place, range, &subject, message);
    }
}

fn shown(ast: &Ast, unread: &Unread) -> TextRange {
    let range = |node: NodeId| TextRange {
        start: ast.statement_start(node),
        end: ast.range(node).end,
    };
    match unread.kind {
        UnreadKind::Attribute | UnreadKind::Variable => ast.range(unread.node),
        UnreadKind::Class | UnreadKind::Function | UnreadKind::Method | UnreadKind::Property => {
            range(unread.node)
        }
        UnreadKind::Import => range(ast.enclosing_statement(unread.node).unwrap_or(unread.node)),
    }
}

fn kind_name(kind: UnreadKind) -> &'static str {
    match kind {
        UnreadKind::Attribute => "attribute",
        UnreadKind::Class => "class",
        UnreadKind::Function => "function",
        UnreadKind::Import => "import",
        UnreadKind::Method => "method",
        UnreadKind::Property => "property",
        UnreadKind::Variable => "variable",
    }
}
