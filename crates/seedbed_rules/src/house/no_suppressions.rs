use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const TOOLS: [&str; 7] = [
    "ruff:", "flake8:", "mypy:", "pylint:", "pyright:", "isort:", "fmt:",
];

pub(crate) const NO_SUPPRESSIONS: Rule = Rule {
    name: "no-suppressions",
    summary: "a comment that silences a linter, a type checker or a formatter",
    advice: "fix the violation and remove the directive",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for comment in file.ast.comments() {
        if comment.shebang || !is_suppression(comment.text) {
            continue;
        }
        let message = format!("lint or type suppression {}", comment.text.trim_end());
        found.push_range(&file.place, comment.range, message);
    }
}

pub(crate) fn is_suppression(comment: &str) -> bool {
    comment
        .split('#')
        .skip(1)
        .any(|rest| is_directive(&rest.trim_start().to_ascii_lowercase()))
}

fn is_directive(text: &str) -> bool {
    if let Some(after) = text.strip_prefix("noqa") {
        return !after.starts_with(|next: char| next.is_alphanumeric() || next == '_');
    }
    if let Some(after) = text.strip_prefix("type:") {
        return after.trim_start().starts_with("ignore");
    }
    TOOLS.iter().any(|tool| text.starts_with(tool))
}
