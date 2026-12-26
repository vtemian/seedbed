mod collapsible_if;
mod compare_with_tuple;
mod dict_lookup;
mod duplicate_isinstance_call;
mod enumerate_for_loop;
mod if_exp;
mod if_with_same_arms;
mod in_dict_keys;
mod multiple_with_statements;
pub(super) mod needless_bool;
mod open_file_with_context_handler;
mod reimplemented_builtin;
mod return_in_try_except_finally;
mod suppressible_exception;
mod uncapitalized_environment_variables;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &collapsible_if::COLLAPSIBLE_IF,
    &compare_with_tuple::COMPARE_WITH_TUPLE,
    &duplicate_isinstance_call::DUPLICATE_ISINSTANCE_CALL,
    &enumerate_for_loop::ENUMERATE_FOR_LOOP,
    &dict_lookup::IF_ELSE_BLOCK_INSTEAD_OF_DICT_LOOKUP,
    &if_exp::IF_ELSE_BLOCK_INSTEAD_OF_IF_EXP,
    &if_with_same_arms::IF_WITH_SAME_ARMS,
    &in_dict_keys::IN_DICT_KEYS,
    &multiple_with_statements::MULTIPLE_WITH_STATEMENTS,
    &needless_bool::NEEDLESS_BOOL,
    &open_file_with_context_handler::OPEN_FILE_WITH_CONTEXT_HANDLER,
    &reimplemented_builtin::REIMPLEMENTED_BUILTIN,
    &return_in_try_except_finally::RETURN_IN_TRY_EXCEPT_FINALLY,
    &suppressible_exception::SUPPRESSIBLE_EXCEPTION,
    &uncapitalized_environment_variables::UNCAPITALIZED_ENVIRONMENT_VARIABLES,
];
