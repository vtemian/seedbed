mod calls;
mod concatenation;
mod process;
mod query;
mod sql;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &calls::PARAMIKO_CALL,
    &process::SUBPROCESS_POPEN_WITH_SHELL,
    &process::SUBPROCESS_WITHOUT_SHELL,
    &process::CALL_WITH_SHELL,
    &process::START_PROCESS_WITH_A_SHELL,
    &process::START_PROCESS_WITH_NO_SHELL,
    &process::START_PROCESS_WITH_PARTIAL_PATH,
    &sql::HARDCODED_SQL_EXPRESSION,
    &process::UNIX_COMMAND_WILDCARD_INJECTION,
    &calls::DJANGO_EXTRA,
    &calls::DJANGO_RAW_SQL,
    &calls::LOGGING_CONFIG_LISTEN,
];
