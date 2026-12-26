mod annotation_context;
mod annotations_and_messages;
mod assigned_call;
mod bandit_code;
mod bandit_config;
mod bandit_shell;
mod bandit_suspicious;
mod binding_facts;
mod brace_format;
mod branches;
mod bugbear_definitions;
mod bugbear_expressions;
mod call_arguments;
mod called;
mod called_names;
mod char_width;
mod class_bases;
mod comment_spans;
mod comparable;
mod comprehensions;
mod constant_values;
mod decorators;
mod definition_visibility;
mod exceptions_and_loops;
mod exported_names;
mod generated_width;
mod guard_tests;
mod identifiers;
mod if_chain;
mod immutability;
mod infinite_iterables;
mod known_stdlib;
mod line_width;
mod literals;
mod logger_calls;
mod method_kind;
mod multiline_strings;
mod naming;
mod natural_order;
mod own_module;
mod own_names;
mod percent_format;
mod physical_lines;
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
mod python_type;
mod pyupgrade_calls;
mod pyupgrade_literals;
mod pyupgrade_typing;
mod reached_binding;
mod resolved_names;
mod returns_and_pie;
mod ruff_collections;
mod ruff_misc;
mod ruff_typing;
mod seen_module;
mod seen_name;
mod shadowing_and_arguments;
mod shared;
mod siblings;
mod side_effects;
mod simplify_expressions;
mod simplify_statements;
mod sites;
mod star_builtins;
mod string_parts;
mod target_version;
mod trees;
mod truthiness;
mod type_checking;
mod typed_bindings;
mod typing_context;
mod typing_places;
mod union_members;
mod unused_locals;

pub(crate) use shared::Shared;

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
