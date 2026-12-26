mod default_except;
pub(super) mod function_only;
mod hashable_keys;
mod is_literal;
mod loop_control;
mod not_implemented;
mod print_syntax;
mod repeated_keys;
mod starred_targets;
mod tuple_tests;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &default_except::DEFAULT_EXCEPT_NOT_LAST,
    &function_only::YIELD_OUTSIDE_FUNCTION,
    &function_only::RETURN_OUTSIDE_FUNCTION,
    &is_literal::IS_LITERAL,
    &loop_control::BREAK_OUTSIDE_LOOP,
    &loop_control::CONTINUE_OUTSIDE_LOOP,
    &not_implemented::RAISE_NOT_IMPLEMENTED,
    &print_syntax::INVALID_PRINT_SYNTAX,
    &repeated_keys::MULTI_VALUE_REPEATED_KEY_LITERAL,
    &repeated_keys::MULTI_VALUE_REPEATED_KEY_VARIABLE,
    &starred_targets::MULTIPLE_STARRED_EXPRESSIONS,
    &tuple_tests::ASSERT_TUPLE,
    &tuple_tests::IF_TUPLE,
];
