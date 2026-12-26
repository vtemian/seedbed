mod is_literal;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[&is_literal::IS_LITERAL];
