mod assignments;
mod calls;
mod expressions;
mod globals;
mod import_self;
mod loops;
mod staticmethod;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &expressions::ASSERT_ON_STRING_LITERAL,
    &staticmethod::BAD_STATICMETHOD_ARGUMENT,
    &globals::GLOBAL_AT_MODULE_LEVEL,
    &globals::GLOBAL_STATEMENT,
    &globals::GLOBAL_VARIABLE_NOT_ASSIGNED,
    &import_self::IMPORT_SELF,
    &expressions::NAMED_EXPR_WITHOUT_CONTEXT,
    &expressions::NAN_COMPARISON,
    &assignments::REDECLARED_ASSIGNED_NAME,
    &assignments::SELF_ASSIGNING_VARIABLE,
    &calls::SUPER_WITHOUT_BRACKETS,
    &calls::UNNECESSARY_LAMBDA,
    &loops::USELESS_ELSE_ON_LOOP,
    &expressions::USELESS_EXCEPTION_STATEMENT,
];
