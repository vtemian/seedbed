mod arguments;
mod casing;
mod definitions;
mod imports;
mod module_name;
mod variables;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &imports::CONSTANT_IMPORTED_AS_NON_CONSTANT,
    &imports::LOWERCASE_IMPORTED_AS_NON_LOWERCASE,
    &imports::CAMELCASE_IMPORTED_AS_LOWERCASE,
    &imports::CAMELCASE_IMPORTED_AS_CONSTANT,
    &imports::CAMELCASE_IMPORTED_AS_ACRONYM,
    &definitions::INVALID_CLASS_NAME,
    &definitions::INVALID_FUNCTION_NAME,
    &definitions::DUNDER_FUNCTION_NAME,
    &definitions::ERROR_SUFFIX_ON_EXCEPTION_NAME,
    &arguments::INVALID_ARGUMENT_NAME,
    &arguments::INVALID_FIRST_ARGUMENT_NAME_FOR_CLASS_METHOD,
    &arguments::INVALID_FIRST_ARGUMENT_NAME_FOR_METHOD,
    &variables::NON_LOWERCASE_VARIABLE_IN_FUNCTION,
    &variables::MIXED_CASE_VARIABLE_IN_CLASS_SCOPE,
    &variables::MIXED_CASE_VARIABLE_IN_GLOBAL_SCOPE,
    &module_name::INVALID_MODULE_NAME,
];
