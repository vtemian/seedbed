mod deprecated_import;
mod functional_classes;
mod non_pep585_annotation;
mod non_pep604_annotation;
mod non_pep646_unpack;
mod non_pep695_generic;
mod non_pep695_type_alias;
mod private_type_parameter;
mod quoted_annotation;
mod replace_str_enum;
mod type_vars;
mod typing_text_str_alias;
mod unnecessary_default_type_args;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &non_pep585_annotation::NON_PEP585_ANNOTATION,
    &non_pep604_annotation::NON_PEP604_UNION,
    &non_pep604_annotation::NON_PEP604_OPTIONAL,
    &functional_classes::TYPED_DICT,
    &functional_classes::NAMED_TUPLE,
    &typing_text_str_alias::TYPING_TEXT_STR_ALIAS,
    &deprecated_import::DEPRECATED_IMPORT,
    &quoted_annotation::QUOTED_ANNOTATION,
    &non_pep695_type_alias::NON_PEP695_TYPE_ALIAS,
    &replace_str_enum::REPLACE_STR_ENUM,
    &unnecessary_default_type_args::UNNECESSARY_DEFAULT_TYPE_ARGS,
    &non_pep646_unpack::NON_PEP646_UNPACK,
    &non_pep695_generic::NON_PEP695_GENERIC_CLASS,
    &non_pep695_generic::NON_PEP695_GENERIC_FUNCTION,
    &private_type_parameter::PRIVATE_TYPE_PARAMETER,
];
