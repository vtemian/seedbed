mod assert_false;
mod assert_raises;
mod cached_method;
mod call_in_default;
mod callable_check;
mod constant_attribute;
mod finally_jump;
mod handlers;
mod loop_overrides;
mod loop_variable;
mod mutable_default;
mod os_environ;
mod parameters;
mod raise_literal;
mod shared;
mod strip_characters;
mod unary_prefix;
mod useless_statements;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &unary_prefix::UNARY_PREFIX_INCREMENT_DECREMENT,
    &os_environ::ASSIGNMENT_TO_OS_ENVIRON,
    &callable_check::UNRELIABLE_CALLABLE_CHECK,
    &strip_characters::STRIP_WITH_MULTI_CHARACTERS,
    &mutable_default::MUTABLE_ARGUMENT_DEFAULT,
    &loop_variable::UNUSED_LOOP_CONTROL_VARIABLE,
    &call_in_default::FUNCTION_CALL_IN_DEFAULT_ARGUMENT,
    &constant_attribute::GET_ATTR_WITH_CONSTANT,
    &constant_attribute::SET_ATTR_WITH_CONSTANT,
    &assert_false::ASSERT_FALSE,
    &finally_jump::JUMP_STATEMENT_IN_FINALLY,
    &handlers::REDUNDANT_TUPLE_IN_EXCEPTION_HANDLER,
    &handlers::DUPLICATE_HANDLER_EXCEPTION,
    &useless_statements::USELESS_COMPARISON,
    &raise_literal::RAISE_LITERAL,
    &assert_raises::ASSERT_RAISES_EXCEPTION,
    &useless_statements::USELESS_EXPRESSION,
    &cached_method::CACHED_INSTANCE_METHOD,
    &loop_overrides::LOOP_VARIABLE_OVERRIDES_ITERATOR,
];
