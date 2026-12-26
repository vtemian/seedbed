mod c_element_tree;
mod error_aliases;
mod lru_cache;
mod open_calls;
mod subprocess_arguments;
mod super_call;
mod type_of_primitive;
mod unittest_alias;
mod useless_class_syntax;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &useless_class_syntax::USELESS_METACLASS_TYPE,
    &type_of_primitive::TYPE_OF_PRIMITIVE,
    &useless_class_syntax::USELESS_OBJECT_INHERITANCE,
    &unittest_alias::DEPRECATED_UNITTEST_ALIAS,
    &super_call::SUPER_CALL_WITH_PARAMETERS,
    &lru_cache::LRU_CACHE_WITHOUT_PARAMETERS,
    &open_calls::REDUNDANT_OPEN_MODES,
    &open_calls::OPEN_ALIAS,
    &subprocess_arguments::REPLACE_UNIVERSAL_NEWLINES,
    &subprocess_arguments::REPLACE_STDOUT_STDERR,
    &c_element_tree::DEPRECATED_C_ELEMENT_TREE,
    &error_aliases::OS_ERROR_ALIAS,
    &lru_cache::LRU_CACHE_WITH_MAXSIZE_NONE,
    &useless_class_syntax::UNNECESSARY_CLASS_PARENTHESES,
    &error_aliases::TIMEOUT_ERROR_ALIAS,
];
