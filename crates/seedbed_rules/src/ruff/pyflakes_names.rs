mod exports;
mod forward_errors;
mod future;
mod redefinitions;
mod star_imports;
mod undefined;
mod unused;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &exports::UNDEFINED_EXPORT,
    &future::FUTURE_FEATURE_NOT_DEFINED,
    &future::LATE_FUTURE_IMPORT,
    &redefinitions::IMPORT_SHADOWED_BY_LOOP_VAR,
    &redefinitions::REDEFINED_WHILE_UNUSED,
    &redefinitions::UNDEFINED_LOCAL,
    &star_imports::UNDEFINED_LOCAL_WITH_IMPORT_STAR,
    &star_imports::UNDEFINED_LOCAL_WITH_IMPORT_STAR_USAGE,
    &star_imports::UNDEFINED_LOCAL_WITH_NESTED_IMPORT_STAR_USAGE,
    &undefined::FORWARD_ANNOTATION_SYNTAX_ERROR,
    &undefined::UNDEFINED_NAME,
    &unused::UNUSED_ANNOTATION,
    &unused::UNUSED_IMPORT,
    &unused::UNUSED_VARIABLE,
];
