mod dict_index_missing_items;
mod import_outside_top_level;
mod iteration_over_set;
mod len_test;
mod missing_maxsplit_arg;
mod non_ascii_import_name;
mod non_ascii_name;
mod single_string_slots;
mod type_variables;
mod unnecessary_direct_lambda_call;
mod useless_import_alias;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &dict_index_missing_items::DICT_INDEX_MISSING_ITEMS,
    &import_outside_top_level::IMPORT_OUTSIDE_TOP_LEVEL,
    &iteration_over_set::ITERATION_OVER_SET,
    &len_test::LEN_TEST,
    &missing_maxsplit_arg::MISSING_MAXSPLIT_ARG,
    &non_ascii_import_name::NON_ASCII_IMPORT_NAME,
    &non_ascii_name::NON_ASCII_NAME,
    &single_string_slots::SINGLE_STRING_SLOTS,
    &type_variables::TYPE_BIVARIANCE,
    &type_variables::TYPE_NAME_INCORRECT_VARIANCE,
    &type_variables::TYPE_PARAM_NAME_MISMATCH,
    &unnecessary_direct_lambda_call::UNNECESSARY_DIRECT_LAMBDA_CALL,
    &useless_import_alias::USELESS_IMPORT_ALIAS,
];
