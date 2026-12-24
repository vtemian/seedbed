use crate::house::blank_after_def::BLANK_AFTER_DEF;
use crate::house::blank_after_return::BLANK_AFTER_RETURN;
use crate::house::block_spacing::BLOCK_SPACING;
use crate::house::nesting::NESTING;
use crate::house::syntax_error::SYNTAX_ERROR;
use crate::rule::Rule;

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &[
        &BLANK_AFTER_DEF,
        &BLANK_AFTER_RETURN,
        &BLOCK_SPACING,
        &NESTING,
        &SYNTAX_ERROR,
    ]
}
