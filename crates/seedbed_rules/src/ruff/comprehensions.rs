mod collection_call;
mod comprehension;
mod fromkeys;
mod generators;
mod in_call;
mod maps;
pub(super) mod shared;
mod sorted;
mod wrapped;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &generators::UNNECESSARY_GENERATOR_LIST,
    &generators::UNNECESSARY_GENERATOR_SET,
    &generators::UNNECESSARY_GENERATOR_DICT,
    &wrapped::UNNECESSARY_LIST_COMPREHENSION_SET,
    &wrapped::UNNECESSARY_LIST_COMPREHENSION_DICT,
    &wrapped::UNNECESSARY_LITERAL_SET,
    &wrapped::UNNECESSARY_LITERAL_DICT,
    &collection_call::UNNECESSARY_COLLECTION_CALL,
    &wrapped::UNNECESSARY_LITERAL_WITHIN_TUPLE_CALL,
    &wrapped::UNNECESSARY_LITERAL_WITHIN_LIST_CALL,
    &wrapped::UNNECESSARY_LIST_CALL,
    &sorted::UNNECESSARY_CALL_AROUND_SORTED,
    &sorted::UNNECESSARY_DOUBLE_CAST_OR_PROCESS,
    &sorted::UNNECESSARY_SUBSCRIPT_REVERSAL,
    &comprehension::UNNECESSARY_COMPREHENSION,
    &maps::UNNECESSARY_MAP,
    &wrapped::UNNECESSARY_LITERAL_WITHIN_DICT_CALL,
    &in_call::UNNECESSARY_COMPREHENSION_IN_CALL,
    &fromkeys::UNNECESSARY_DICT_COMPREHENSION_FOR_ITERABLE,
];
