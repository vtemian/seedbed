mod assert_used;
mod bad_file_permissions;
mod exec_builtin;
mod flask_debug;
mod hardcoded_strings;
mod passwords;
mod request_without_timeout;
mod tarfile_members;
mod try_except;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &assert_used::ASSERT,
    &exec_builtin::EXEC_BUILTIN,
    &bad_file_permissions::BAD_FILE_PERMISSIONS,
    &hardcoded_strings::HARDCODED_BIND_ALL_INTERFACES,
    &passwords::HARDCODED_PASSWORD_STRING,
    &passwords::HARDCODED_PASSWORD_FUNC_ARG,
    &passwords::HARDCODED_PASSWORD_DEFAULT,
    &hardcoded_strings::HARDCODED_TEMP_FILE,
    &try_except::TRY_EXCEPT_PASS,
    &try_except::TRY_EXCEPT_CONTINUE,
    &request_without_timeout::REQUEST_WITHOUT_TIMEOUT,
    &flask_debug::FLASK_DEBUG_TRUE,
    &tarfile_members::TARFILE_UNSAFE_MEMBERS,
];
