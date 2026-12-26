mod ambiguous;
mod bare_except;
mod lambda_assignment;
mod none_comparison;
mod not_test;
mod true_false_comparison;
mod type_comparison;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &ambiguous::AMBIGUOUS_VARIABLE_NAME,
    &ambiguous::AMBIGUOUS_CLASS_NAME,
    &ambiguous::AMBIGUOUS_FUNCTION_NAME,
    &bare_except::BARE_EXCEPT,
    &lambda_assignment::LAMBDA_ASSIGNMENT,
    &not_test::NOT_IN_TEST,
    &not_test::NOT_IS_TEST,
    &true_false_comparison::TRUE_FALSE_COMPARISON,
    &type_comparison::TYPE_COMPARISON,
    &none_comparison::NONE_COMPARISON,
];
