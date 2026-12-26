mod any_type;
mod blind_except;
mod code_text;
mod commented_code;
mod complex_structure;
mod exception_messages;
mod parameter_types;
mod printing;
mod return_types;
mod signatures;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &any_type::ANY_TYPE,
    &blind_except::BLIND_EXCEPT,
    &commented_code::COMMENTED_OUT_CODE,
    &complex_structure::COMPLEX_STRUCTURE,
    &exception_messages::DOT_FORMAT_IN_EXCEPTION,
    &exception_messages::F_STRING_IN_EXCEPTION,
    &exception_messages::RAW_STRING_IN_EXCEPTION,
    &return_types::CLASS_METHOD_RETURN,
    &return_types::PRIVATE_FUNCTION_RETURN,
    &return_types::SPECIAL_METHOD_RETURN,
    &return_types::STATIC_METHOD_RETURN,
    &return_types::PUBLIC_FUNCTION_RETURN,
    &parameter_types::ARGS_TYPE,
    &parameter_types::ARGUMENT_TYPE,
    &parameter_types::KWARGS_TYPE,
    &printing::P_PRINT,
    &printing::PRINT,
];
