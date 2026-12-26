mod bases_and_slots;
mod declarations;
mod dunder_all;
mod function_exits;
mod init_method;
mod return_types;
mod special_signature;

use seedbed_python::NodeId;
use seedbed_python_semantic::Place;

use crate::ruff::resolved_names;
use crate::rule::Rule;
use crate::run::FileContext;

pub(crate) const RULES: &[&Rule] = &[
    &bases_and_slots::DUPLICATE_BASES,
    &bases_and_slots::NON_SLOT_ASSIGNMENT,
    &declarations::LOAD_BEFORE_GLOBAL_DECLARATION,
    &declarations::NONLOCAL_AND_GLOBAL,
    &declarations::NONLOCAL_WITHOUT_BINDING,
    &dunder_all::INVALID_ALL_FORMAT,
    &dunder_all::INVALID_ALL_OBJECT,
    &init_method::RETURN_IN_INIT,
    &init_method::YIELD_IN_INIT,
    &return_types::INVALID_BOOL_RETURN_TYPE,
    &return_types::INVALID_BYTES_RETURN_TYPE,
    &return_types::INVALID_HASH_RETURN_TYPE,
    &return_types::INVALID_INDEX_RETURN_TYPE,
    &return_types::INVALID_LENGTH_RETURN_TYPE,
    &return_types::INVALID_STR_RETURN_TYPE,
    &special_signature::UNEXPECTED_SPECIAL_METHOD_SIGNATURE,
];

fn names_builtin(file: &FileContext<'_>, node: NodeId, name: &str) -> bool {
    resolved_names::is_builtin_named(file, Place::file(node), name)
}
