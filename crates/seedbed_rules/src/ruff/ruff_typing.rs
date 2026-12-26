mod asserts;
mod calls;
mod cast_to_int;
mod definitions;
mod operators;
mod sorted;
mod suppression;
mod unions;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &asserts::ASSERT_PRINT,
    &calls::DECIMAL_FLOAT,
    &calls::DEFAULT_FACTORY,
    &asserts::ASSERT_LITERAL,
    &suppression::SUPPRESSION,
    &calls::MAP_INT_VERSION,
    &calls::MUTABLE_FROMKEYS,
    &unions::NEVER_UNION,
    &unions::NONE_NOT_AT_END,
    &operators::CHAINED,
    &definitions::POST_INIT,
    &calls::RAISES_PATTERN,
    &cast_to_int::CAST_TO_INT,
    &calls::EMPTY_DEQUE,
    &unions::NESTED_LITERAL,
    &sorted::UNSORTED_ALL,
    &sorted::UNSORTED_SLOTS,
    &operators::USELESS_IF,
];
