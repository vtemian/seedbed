use std::sync::LazyLock;

use crate::rule::Rule;
use crate::structure::unused::UNEXEMPTED;
use crate::{docs, house, ruff, structure};

static ALL: LazyLock<Vec<&'static Rule>> = LazyLock::new(collected);

fn collected() -> Vec<&'static Rule> {
    let own = [house::RULES, structure::RULES, docs::RULES];
    let families = own.iter().chain(ruff::FAMILIES);
    let mut rules: Vec<&'static Rule> =
        families.flat_map(|family| family.iter().copied()).collect();
    rules.sort_unstable_by_key(|rule| rule.name);
    rules
}

#[must_use]
pub fn all() -> &'static [&'static Rule] {
    &ALL
}

#[must_use]
pub fn unexempted() -> &'static [&'static Rule] {
    &[&UNEXEMPTED]
}
