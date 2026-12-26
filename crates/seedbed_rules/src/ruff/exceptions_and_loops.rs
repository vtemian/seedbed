mod checks;
mod dict_iterator;
mod logging_calls;
mod loops;
mod manual;
mod raises;
mod reraises;
mod statements;
mod targets;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &logging_calls::ERROR_INSTEAD_OF_EXCEPTION,
    &dict_iterator::INCORRECT_DICT_ITERATOR,
    &manual::MANUAL_DICT_COMPREHENSION,
    &manual::MANUAL_LIST_COMPREHENSION,
    &manual::MANUAL_LIST_COPY,
    &raises::RAISE_VANILLA_ARGS,
    &raises::RAISE_VANILLA_CLASS,
    &raises::RAISE_WITHIN_TRY,
    &reraises::TRY_CONSIDER_ELSE,
    &loops::TRY_EXCEPT_IN_LOOP,
    &checks::TYPE_CHECK_WITHOUT_TYPE_ERROR,
    &loops::UNNECESSARY_LIST_CAST,
    &reraises::USELESS_TRY_EXCEPT,
    &logging_calls::VERBOSE_LOG_MESSAGE,
    &reraises::VERBOSE_RAISE,
];
