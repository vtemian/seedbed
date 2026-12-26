mod datetime_timezone_utc;
mod deprecated_mock_import;
mod extraneous_parentheses;
mod f_string;
mod format_literals;
mod import_bindings;
mod native_literals;
mod outdated_version_block;
mod printf_string_formatting;
mod unicode_kind_prefix;
mod unnecessary_builtin_import;
mod unnecessary_encode_utf8;
mod unnecessary_future_import;
mod useless_class_metaclass_type;
mod utf8_encoding_declaration;
mod yield_in_for_loop;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &datetime_timezone_utc::DATETIME_TIMEZONE_UTC,
    &deprecated_mock_import::DEPRECATED_MOCK_IMPORT,
    &extraneous_parentheses::EXTRANEOUS_PARENTHESES,
    &f_string::F_STRING,
    &format_literals::FORMAT_LITERALS,
    &native_literals::NATIVE_LITERALS,
    &outdated_version_block::OUTDATED_VERSION_BLOCK,
    &printf_string_formatting::PRINTF_STRING_FORMATTING,
    &unicode_kind_prefix::UNICODE_KIND_PREFIX,
    &unnecessary_builtin_import::UNNECESSARY_BUILTIN_IMPORT,
    &unnecessary_encode_utf8::UNNECESSARY_ENCODE_UTF8,
    &unnecessary_future_import::UNNECESSARY_FUTURE_IMPORT,
    &useless_class_metaclass_type::USELESS_CLASS_METACLASS_TYPE,
    &utf8_encoding_declaration::UTF8_ENCODING_DECLARATION,
    &yield_in_for_loop::YIELD_IN_FOR_LOOP,
];
