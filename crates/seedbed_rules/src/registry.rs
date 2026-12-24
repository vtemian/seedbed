use crate::house::cognitive_complexity::COGNITIVE_COMPLEXITY;
use crate::house::function_size::FUNCTION_SIZE;
use crate::house::nesting::NESTING;
use crate::house::syntax_error::SYNTAX_ERROR;
use crate::rule::Rule;

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &[
        &COGNITIVE_COMPLEXITY,
        &FUNCTION_SIZE,
        &NESTING,
        &SYNTAX_ERROR,
    ]
}
