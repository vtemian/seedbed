use crate::house::nesting::NESTING;
use crate::house::syntax_error::SYNTAX_ERROR;
use crate::rule::Rule;

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &[&NESTING, &SYNTAX_ERROR]
}
