pub(crate) mod annotation;
pub(crate) mod blank_after_def;
pub(crate) mod blank_after_return;
pub(crate) mod block_spacing;
mod bound_names;
pub(crate) mod cognitive_complexity;
mod expressions;
pub(crate) mod file_size;
pub(crate) mod function_size;
pub(crate) mod import_time_config;
pub(crate) mod interpolated_docstring;
pub(crate) mod log_arguments;
pub(crate) mod named_intermediates;
pub(crate) mod names;
pub(crate) mod nested_sequences;
pub(crate) mod nesting;
pub(crate) mod no_any;
pub(crate) mod no_cast;
pub(crate) mod no_coercion;
pub(crate) mod no_comments;
pub(crate) mod no_deps_bags;
pub(crate) mod no_docstrings;
pub(crate) mod no_suppressions;
pub(crate) mod private_names;
pub(crate) mod process_starts;
mod raw_text;
pub(crate) mod record_shapes;
mod reporting;
mod spacing;
mod sql_shape;
pub(crate) mod sql_text;
pub(crate) mod sync_in_async;
pub(crate) mod syntax_error;
pub(crate) mod untyped_collections;
pub(crate) mod written;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &blank_after_def::BLANK_AFTER_DEF,
    &blank_after_return::BLANK_AFTER_RETURN,
    &block_spacing::BLOCK_SPACING,
    &cognitive_complexity::COGNITIVE_COMPLEXITY,
    &file_size::FILE_SIZE,
    &function_size::FUNCTION_SIZE,
    &import_time_config::IMPORT_TIME_CONFIG,
    &interpolated_docstring::INTERPOLATED_DOCSTRING,
    &log_arguments::LOG_ARGUMENTS,
    &named_intermediates::NAMED_INTERMEDIATES,
    &names::NAMES,
    &nested_sequences::NESTED_SEQUENCES,
    &nesting::NESTING,
    &no_any::NO_ANY,
    &no_cast::NO_CAST,
    &no_coercion::NO_COERCION,
    &no_comments::NO_COMMENTS,
    &no_deps_bags::NO_DEPS_BAGS,
    &no_docstrings::NO_DOCSTRINGS,
    &no_suppressions::NO_SUPPRESSIONS,
    &private_names::PRIVATE_NAMES,
    &process_starts::PROCESS_STARTS,
    &record_shapes::RECORD_SHAPES,
    &sql_text::SQL_TEXT,
    &sync_in_async::SYNC_IN_ASYNC,
    &syntax_error::SYNTAX_ERROR,
    &untyped_collections::UNTYPED_COLLECTIONS,
];
