use crate::diagnostic::Diagnostics;
use crate::house::no_suppressions::is_suppression;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const NO_COMMENTS: Rule = Rule {
    name: "no-comments",
    summary: "a comment other than a shebang on the first line",
    advice: "delete it, or encode the constraint in a test, a type, a name or a lint rule",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for comment in file.ast.comments() {
        if comment.shebang || is_suppression(comment.text) {
            continue;
        }
        let message = format!("comment: {}", comment.text.trim_end());
        found.push_range(&file.place, comment.range, message);
    }
}
