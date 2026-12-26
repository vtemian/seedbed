use seedbed_python::NodeId;
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REPLACE_UNIVERSAL_NEWLINES: Rule = Rule {
    name: "replace-universal-newlines",
    summary: "universal_newlines= passed to subprocess.run",
    advice: "pass text= instead",
    origin: Origin::Ruff("UP021"),
    exempt_roles: &[],
    check: Check::File(check_newlines),
};

pub(super) const REPLACE_STDOUT_STDERR: Rule = Rule {
    name: "replace-stdout-stderr",
    summary: "stdout and stderr both set to PIPE in subprocess.run",
    advice: "pass capture_output=True",
    origin: Origin::Ruff("UP022"),
    exempt_roles: &[],
    check: Check::File(check_pipes),
};

fn check_newlines(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let Some((keyword, _)) = call.keyword("universal_newlines") else {
            continue;
        };
        if seen_name::calls(file, site, "subprocess.run") {
            let message = "`universal_newlines` is deprecated, use `text`".to_owned();
            found.push_range(&file.place, site.range(keyword), message);
        }
    }
}

fn check_pipes(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let (Some((_, stdout)), Some((_, stderr))) =
            (call.keyword("stdout"), call.keyword("stderr"))
        else {
            continue;
        };
        if seen_name::calls(file, site, "subprocess.run")
            && is_pipe(file, site, stdout)
            && is_pipe(file, site, stderr)
        {
            let message = "prefer `capture_output` over sending stdout and stderr to PIPE";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn is_pipe(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    seen_name::qualified_name(file, site.place(node)).is_some_and(|name| name.is("subprocess.PIPE"))
}
