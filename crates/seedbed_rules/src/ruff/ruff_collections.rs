mod class_defaults;
mod classes;
mod concatenation;
mod confusables;
mod conversion;
mod dangling;
mod dataclasses;
mod first_element;
mod implicit_optional;
mod index_type;
mod key_check;
mod names;
mod pairwise;
mod summation;
mod text;
mod walrus;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &text::AMBIGUOUS_UNICODE_CHARACTER_STRING,
    &text::AMBIGUOUS_UNICODE_CHARACTER_DOCSTRING,
    &text::AMBIGUOUS_UNICODE_CHARACTER_COMMENT,
    &concatenation::COLLECTION_LITERAL_CONCATENATION,
    &dangling::ASYNCIO_DANGLING_TASK,
    &pairwise::ZIP_INSTEAD_OF_PAIRWISE,
    &dataclasses::MUTABLE_DATACLASS_DEFAULT,
    &dataclasses::FUNCTION_CALL_IN_DATACLASS_DEFAULT_ARGUMENT,
    &conversion::EXPLICIT_F_STRING_TYPE_CONVERSION,
    &class_defaults::MUTABLE_CLASS_DEFAULT,
    &implicit_optional::IMPLICIT_OPTIONAL,
    &first_element::UNNECESSARY_ITERABLE_ALLOCATION_FOR_FIRST_ELEMENT,
    &index_type::INVALID_INDEX_TYPE,
    &summation::QUADRATIC_LIST_SUMMATION,
    &walrus::ASSIGNMENT_IN_ASSERT,
    &key_check::UNNECESSARY_KEY_CHECK,
];
