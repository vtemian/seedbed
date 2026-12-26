mod conditional;
mod contradiction;
mod dict_get;
mod negation;
mod none_default;
mod shared;
mod short_circuit;
mod static_split;
mod yoda;
mod zip_items;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &negation::NEGATE_EQUAL_OP,
    &negation::NEGATE_NOT_EQUAL_OP,
    &negation::DOUBLE_NEGATION,
    &conditional::IF_EXPR_WITH_TRUE_FALSE,
    &conditional::IF_EXPR_WITH_FALSE_TRUE,
    &conditional::IF_EXPR_WITH_TWISTED_ARMS,
    &contradiction::EXPR_AND_NOT_EXPR,
    &contradiction::EXPR_OR_NOT_EXPR,
    &short_circuit::EXPR_OR_TRUE,
    &short_circuit::EXPR_AND_FALSE,
    &yoda::YODA_CONDITIONS,
    &dict_get::IF_ELSE_BLOCK_INSTEAD_OF_DICT_GET,
    &static_split::SPLIT_STATIC_STRING,
    &none_default::DICT_GET_WITH_NONE_DEFAULT,
    &zip_items::ZIP_DICT_KEYS_AND_VALUES,
];
