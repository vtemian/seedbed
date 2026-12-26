mod annotations_and_messages;
mod bandit_code;
mod bandit_config;
mod bandit_shell;
mod bandit_suspicious;
mod bugbear_definitions;
mod bugbear_expressions;
mod comprehensions;
mod exceptions_and_loops;
mod literals;
mod naming;
mod pycodestyle_lines;
mod pycodestyle_statements;
mod pyflakes_format;
mod pyflakes_names;
mod pyflakes_statements;
mod pylint_calls;
mod pylint_convention;
mod pylint_definitions;
mod pylint_hazards;
mod pylint_refactor;
mod pylint_statements;
mod pyupgrade_calls;
mod pyupgrade_literals;
mod pyupgrade_typing;
mod returns_and_pie;
mod ruff_collections;
mod ruff_misc;
mod ruff_typing;
mod shadowing_and_arguments;
mod simplify_expressions;
mod simplify_statements;
mod trees;

use crate::rule::Rule;

pub(crate) const FAMILIES: &[&[&Rule]] = &[
    annotations_and_messages::RULES,
    bandit_code::RULES,
    bandit_config::RULES,
    bandit_shell::RULES,
    bandit_suspicious::RULES,
    bugbear_definitions::RULES,
    bugbear_expressions::RULES,
    comprehensions::RULES,
    exceptions_and_loops::RULES,
    naming::RULES,
    pycodestyle_lines::RULES,
    pycodestyle_statements::RULES,
    pyflakes_format::RULES,
    pyflakes_names::RULES,
    pyflakes_statements::RULES,
    pylint_calls::RULES,
    pylint_convention::RULES,
    pylint_definitions::RULES,
    pylint_hazards::RULES,
    pylint_refactor::RULES,
    pylint_statements::RULES,
    pyupgrade_calls::RULES,
    pyupgrade_literals::RULES,
    pyupgrade_typing::RULES,
    returns_and_pie::RULES,
    ruff_collections::RULES,
    ruff_misc::RULES,
    ruff_typing::RULES,
    shadowing_and_arguments::RULES,
    simplify_expressions::RULES,
    simplify_statements::RULES,
];
