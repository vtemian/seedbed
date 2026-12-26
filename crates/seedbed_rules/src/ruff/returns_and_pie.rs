mod calls;
mod class_bodies;
mod function;
mod implicit_return;
mod placeholder;
mod returns;
mod spreads;
mod startswith;
mod superfluous_else;
mod unnecessary_assign;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &placeholder::UNNECESSARY_PLACEHOLDER,
    &class_bodies::DUPLICATE_CLASS_FIELD_DEFINITION,
    &class_bodies::NON_UNIQUE_ENUMS,
    &spreads::UNNECESSARY_SPREAD,
    &calls::UNNECESSARY_DICT_KWARGS,
    &spreads::REIMPLEMENTED_CONTAINER_BUILTIN,
    &calls::UNNECESSARY_RANGE_START,
    &startswith::MULTIPLE_STARTS_ENDS_WITH,
    &returns::UNNECESSARY_RETURN_NONE,
    &returns::IMPLICIT_RETURN_VALUE,
    &implicit_return::IMPLICIT_RETURN,
    &unnecessary_assign::UNNECESSARY_ASSIGN,
    &superfluous_else::SUPERFLUOUS_ELSE_RETURN,
    &superfluous_else::SUPERFLUOUS_ELSE_RAISE,
    &superfluous_else::SUPERFLUOUS_ELSE_CONTINUE,
    &superfluous_else::SUPERFLUOUS_ELSE_BREAK,
];
