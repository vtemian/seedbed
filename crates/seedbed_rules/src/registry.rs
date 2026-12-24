use crate::house::blank_after_def::BLANK_AFTER_DEF;
use crate::house::blank_after_return::BLANK_AFTER_RETURN;
use crate::house::block_spacing::BLOCK_SPACING;
use crate::house::cognitive_complexity::COGNITIVE_COMPLEXITY;
use crate::house::file_size::FILE_SIZE;
use crate::house::function_size::FUNCTION_SIZE;
use crate::house::import_time_config::IMPORT_TIME_CONFIG;
use crate::house::interpolated_docstring::INTERPOLATED_DOCSTRING;
use crate::house::log_arguments::LOG_ARGUMENTS;
use crate::house::names::NAMES;
use crate::house::nesting::NESTING;
use crate::house::no_comments::NO_COMMENTS;
use crate::house::no_docstrings::NO_DOCSTRINGS;
use crate::house::no_suppressions::NO_SUPPRESSIONS;
use crate::house::private_names::PRIVATE_NAMES;
use crate::house::process_starts::PROCESS_STARTS;
use crate::house::sql_text::SQL_TEXT;
use crate::house::syntax_error::SYNTAX_ERROR;
use crate::rule::Rule;

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &[
        &BLANK_AFTER_DEF,
        &BLANK_AFTER_RETURN,
        &BLOCK_SPACING,
        &COGNITIVE_COMPLEXITY,
        &FILE_SIZE,
        &FUNCTION_SIZE,
        &IMPORT_TIME_CONFIG,
        &INTERPOLATED_DOCSTRING,
        &LOG_ARGUMENTS,
        &NAMES,
        &NESTING,
        &NO_COMMENTS,
        &NO_DOCSTRINGS,
        &NO_SUPPRESSIONS,
        &PRIVATE_NAMES,
        &PROCESS_STARTS,
        &SQL_TEXT,
        &SYNTAX_ERROR,
    ]
}
