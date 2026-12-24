use crate::house::blank_after_def::BLANK_AFTER_DEF;
use crate::house::blank_after_return::BLANK_AFTER_RETURN;
use crate::house::block_spacing::BLOCK_SPACING;
use crate::house::cognitive_complexity::COGNITIVE_COMPLEXITY;
use crate::house::file_size::FILE_SIZE;
use crate::house::function_size::FUNCTION_SIZE;
use crate::house::interpolated_docstring::INTERPOLATED_DOCSTRING;
use crate::house::names::NAMES;
use crate::house::nesting::NESTING;
use crate::house::no_any::NO_ANY;
use crate::house::no_cast::NO_CAST;
use crate::house::no_comments::NO_COMMENTS;
use crate::house::no_deps_bags::NO_DEPS_BAGS;
use crate::house::no_docstrings::NO_DOCSTRINGS;
use crate::house::no_suppressions::NO_SUPPRESSIONS;
use crate::house::private_names::PRIVATE_NAMES;
use crate::house::record_shapes::RECORD_SHAPES;
use crate::house::sync_in_async::SYNC_IN_ASYNC;
use crate::house::syntax_error::SYNTAX_ERROR;
use crate::house::untyped_collections::UNTYPED_COLLECTIONS;
use crate::rule::Rule;
use crate::structure::secret_registration::SECRET_REGISTRATION;

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &[
        &BLANK_AFTER_DEF,
        &BLANK_AFTER_RETURN,
        &BLOCK_SPACING,
        &COGNITIVE_COMPLEXITY,
        &FILE_SIZE,
        &FUNCTION_SIZE,
        &INTERPOLATED_DOCSTRING,
        &NAMES,
        &NESTING,
        &NO_ANY,
        &NO_CAST,
        &NO_COMMENTS,
        &NO_DEPS_BAGS,
        &NO_DOCSTRINGS,
        &NO_SUPPRESSIONS,
        &PRIVATE_NAMES,
        &RECORD_SHAPES,
        &SECRET_REGISTRATION,
        &SYNC_IN_ASYNC,
        &SYNTAX_ERROR,
        &UNTYPED_COLLECTIONS,
    ]
}
