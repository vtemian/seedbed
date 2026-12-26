mod abstract_base_class;
mod calls;
mod duplicate_value;
mod exception_handlers;
mod explicit_strict;
mod f_string_docstring;
mod function_uses_loop_variable;
mod raise_without_from;
mod reuse_of_groupby;
mod static_key;
mod type_annotation;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &abstract_base_class::ABSTRACT_BASE_CLASS_WITHOUT_ABSTRACT_METHOD,
    &abstract_base_class::EMPTY_METHOD_WITHOUT_ABSTRACT_DECORATOR,
    &calls::MUTABLE_CONTEXTVAR_DEFAULT,
    &calls::NO_EXPLICIT_STACKLEVEL,
    &calls::RE_SUB_POSITIONAL_ARGS,
    &calls::STAR_ARG_UNPACKING_AFTER_KEYWORD_ARG,
    &calls::USELESS_CONTEXTLIB_SUPPRESS,
    &duplicate_value::DUPLICATE_VALUE,
    &exception_handlers::DUPLICATE_TRY_BLOCK_EXCEPTION,
    &exception_handlers::EXCEPT_WITH_EMPTY_TUPLE,
    &exception_handlers::EXCEPT_WITH_NON_EXCEPTION_CLASSES,
    &explicit_strict::BATCHED_WITHOUT_EXPLICIT_STRICT,
    &explicit_strict::MAP_WITHOUT_EXPLICIT_STRICT,
    &explicit_strict::ZIP_WITHOUT_EXPLICIT_STRICT,
    &f_string_docstring::F_STRING_DOCSTRING,
    &function_uses_loop_variable::FUNCTION_USES_LOOP_VARIABLE,
    &raise_without_from::RAISE_WITHOUT_FROM_INSIDE_EXCEPT,
    &reuse_of_groupby::REUSE_OF_GROUPBY_GENERATOR,
    &static_key::STATIC_KEY_DICT_COMPREHENSION,
    &type_annotation::UNINTENTIONAL_TYPE_ANNOTATION,
];
