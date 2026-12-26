pub(super) mod async_context;
mod bare_raise;
mod envvar;
mod format_character;
mod format_type;
mod index_error;
mod invalid_characters;
mod keyword_repeated;
mod logging;
mod singledispatch;
mod strip_call;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &async_context::AWAIT_OUTSIDE_ASYNC,
    &async_context::YIELD_FROM_IN_ASYNC_FUNCTION,
    &strip_call::BAD_STR_STRIP_CALL,
    &format_character::BAD_STRING_FORMAT_CHARACTER,
    &format_type::BAD_STRING_FORMAT_TYPE,
    &invalid_characters::BIDIRECTIONAL_UNICODE,
    &invalid_characters::BACKSPACE,
    &invalid_characters::SUB,
    &invalid_characters::ESC,
    &invalid_characters::ZERO_WIDTH_SPACE,
    &envvar::INVALID_ENVVAR_VALUE,
    &logging::TOO_FEW_ARGS,
    &logging::TOO_MANY_ARGS,
    &bare_raise::MISPLACED_BARE_RAISE,
    &index_error::POTENTIAL_INDEX_ERROR,
    &keyword_repeated::REPEATED_KEYWORD_ARGUMENT,
    &singledispatch::SINGLEDISPATCH_METHOD,
    &singledispatch::SINGLEDISPATCHMETHOD_FUNCTION,
];
