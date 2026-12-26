mod builtin_names;
mod module_name;
mod type_checking;
mod unused_arguments;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &builtin_names::BUILTIN_VARIABLE_SHADOWING,
    &builtin_names::BUILTIN_ARGUMENT_SHADOWING,
    &builtin_names::BUILTIN_ATTRIBUTE_SHADOWING,
    &builtin_names::BUILTIN_IMPORT_SHADOWING,
    &builtin_names::BUILTIN_LAMBDA_ARGUMENT_SHADOWING,
    &module_name::STDLIB_MODULE_SHADOWING,
    &unused_arguments::UNUSED_FUNCTION_ARGUMENT,
    &unused_arguments::UNUSED_METHOD_ARGUMENT,
    &unused_arguments::UNUSED_CLASS_METHOD_ARGUMENT,
    &unused_arguments::UNUSED_STATIC_METHOD_ARGUMENT,
    &unused_arguments::UNUSED_LAMBDA_ARGUMENT,
    &type_checking::RUNTIME_IMPORT_IN_TYPE_CHECKING_BLOCK,
    &type_checking::EMPTY_TYPE_CHECKING_BLOCK,
    &type_checking::RUNTIME_CAST_VALUE,
    &type_checking::RUNTIME_STRING_UNION,
];
