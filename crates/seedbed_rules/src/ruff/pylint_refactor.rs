mod branches;
mod calls;
mod chains;
mod comparisons;
mod definitions;
mod empty_comment;
mod index_lookup;
mod magic_value;
mod names;
mod redefined_argument;
mod repeated_equality;
mod sizes;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &chains::BOOLEAN_CHAINED_COMPARISON,
    &comparisons::COMPARISON_OF_CONSTANT,
    &comparisons::COMPARISON_WITH_ITSELF,
    &magic_value::MAGIC_VALUE_COMPARISON,
    &repeated_equality::REPEATED_EQUALITY_COMPARISON,
    &branches::COLLAPSIBLE_ELSE_IF,
    &branches::IF_STMT_MIN_MAX,
    &empty_comment::EMPTY_COMMENT,
    &calls::MANUAL_FROM_IMPORT,
    &calls::SYS_EXIT_ALIAS,
    &definitions::PROPERTY_WITH_PARAMETERS,
    &definitions::STOP_ITERATION_RETURN,
    &definitions::USELESS_RETURN,
    &redefined_argument::REDEFINED_ARGUMENT_FROM_LOCAL,
    &sizes::TOO_MANY_ARGUMENTS,
    &sizes::TOO_MANY_POSITIONAL_ARGUMENTS,
    &sizes::TOO_MANY_BRANCHES,
    &sizes::TOO_MANY_RETURN_STATEMENTS,
    &sizes::TOO_MANY_STATEMENTS,
    &index_lookup::UNNECESSARY_DICT_INDEX_LOOKUP,
    &index_lookup::UNNECESSARY_LIST_INDEX_LOOKUP,
];
