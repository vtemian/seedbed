mod bad_open_mode;
mod binary_op_exception;
mod calls;
mod eq_without_hash;
mod invalid_envvar_default;
mod nested_min_max;
mod redefined_loop_name;
mod self_or_cls_assignment;
mod shallow_copy_environ;
mod subprocess_popen_preexec_fn;
mod subprocess_run_without_check;
mod useless_with_lock;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &bad_open_mode::BAD_OPEN_MODE,
    &binary_op_exception::BINARY_OP_EXCEPTION,
    &eq_without_hash::EQ_WITHOUT_HASH,
    &invalid_envvar_default::INVALID_ENVVAR_DEFAULT,
    &nested_min_max::NESTED_MIN_MAX,
    &redefined_loop_name::REDEFINED_LOOP_NAME,
    &self_or_cls_assignment::SELF_OR_CLS_ASSIGNMENT,
    &shallow_copy_environ::SHALLOW_COPY_ENVIRON,
    &subprocess_popen_preexec_fn::SUBPROCESS_POPEN_PREEXEC_FN,
    &subprocess_run_without_check::SUBPROCESS_RUN_WITHOUT_CHECK,
    &useless_with_lock::USELESS_WITH_LOCK,
];
