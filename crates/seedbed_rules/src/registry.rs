use crate::docs::decision_records::DECISION_RECORDS;
use crate::docs::doc_paths::DOC_PATHS;
use crate::docs::scripts_index::SCRIPTS_INDEX;
use crate::docs::template_markup::TEMPLATE_MARKUP;
use crate::house::blank_after_def::BLANK_AFTER_DEF;
use crate::house::blank_after_return::BLANK_AFTER_RETURN;
use crate::house::block_spacing::BLOCK_SPACING;
use crate::house::cognitive_complexity::COGNITIVE_COMPLEXITY;
use crate::house::file_size::FILE_SIZE;
use crate::house::function_size::FUNCTION_SIZE;
use crate::house::import_time_config::IMPORT_TIME_CONFIG;
use crate::house::interpolated_docstring::INTERPOLATED_DOCSTRING;
use crate::house::log_arguments::LOG_ARGUMENTS;
use crate::house::named_intermediates::NAMED_INTERMEDIATES;
use crate::house::names::NAMES;
use crate::house::nested_sequences::NESTED_SEQUENCES;
use crate::house::nesting::NESTING;
use crate::house::no_any::NO_ANY;
use crate::house::no_cast::NO_CAST;
use crate::house::no_coercion::NO_COERCION;
use crate::house::no_comments::NO_COMMENTS;
use crate::house::no_deps_bags::NO_DEPS_BAGS;
use crate::house::no_docstrings::NO_DOCSTRINGS;
use crate::house::no_suppressions::NO_SUPPRESSIONS;
use crate::house::private_names::PRIVATE_NAMES;
use crate::house::process_starts::PROCESS_STARTS;
use crate::house::record_shapes::RECORD_SHAPES;
use crate::house::sql_text::SQL_TEXT;
use crate::house::sync_in_async::SYNC_IN_ASYNC;
use crate::house::syntax_error::SYNTAX_ERROR;
use crate::house::untyped_collections::UNTYPED_COLLECTIONS;
use crate::rule::Rule;
use crate::structure::banned_imports::BANNED_IMPORTS;
use crate::structure::classes::CLASSES;
use crate::structure::guarded_awaits::GUARDED_AWAITS;
use crate::structure::import_contracts::IMPORT_CONTRACTS;
use crate::structure::indirection::INDIRECTION;
use crate::structure::one_liners::ONE_LINERS;
use crate::structure::owned_literals::OWNED_LITERALS;
use crate::structure::route_modules::ROUTE_MODULES;
use crate::structure::secret_registration::SECRET_REGISTRATION;
use crate::structure::shared_fan_in::SHARED_FAN_IN;
use crate::structure::short_functions::SHORT_FUNCTIONS;
use crate::structure::unused::{UNEXEMPTED, UNUSED};
use crate::structure::vocabulary::VOCABULARY;

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &[
        &BANNED_IMPORTS,
        &BLANK_AFTER_DEF,
        &BLANK_AFTER_RETURN,
        &BLOCK_SPACING,
        &CLASSES,
        &COGNITIVE_COMPLEXITY,
        &DECISION_RECORDS,
        &DOC_PATHS,
        &FILE_SIZE,
        &FUNCTION_SIZE,
        &GUARDED_AWAITS,
        &IMPORT_CONTRACTS,
        &IMPORT_TIME_CONFIG,
        &INDIRECTION,
        &INTERPOLATED_DOCSTRING,
        &LOG_ARGUMENTS,
        &NAMED_INTERMEDIATES,
        &NAMES,
        &NESTED_SEQUENCES,
        &NESTING,
        &NO_ANY,
        &NO_CAST,
        &NO_COERCION,
        &NO_COMMENTS,
        &NO_DEPS_BAGS,
        &NO_DOCSTRINGS,
        &NO_SUPPRESSIONS,
        &ONE_LINERS,
        &OWNED_LITERALS,
        &PRIVATE_NAMES,
        &PROCESS_STARTS,
        &RECORD_SHAPES,
        &ROUTE_MODULES,
        &SCRIPTS_INDEX,
        &SECRET_REGISTRATION,
        &SHARED_FAN_IN,
        &SHORT_FUNCTIONS,
        &SQL_TEXT,
        &SYNC_IN_ASYNC,
        &SYNTAX_ERROR,
        &TEMPLATE_MARKUP,
        &UNTYPED_COLLECTIONS,
        &UNUSED,
        &VOCABULARY,
    ]
}

#[must_use]
pub fn unexempted() -> &'static [&'static Rule] {
    &[&UNEXEMPTED]
}
