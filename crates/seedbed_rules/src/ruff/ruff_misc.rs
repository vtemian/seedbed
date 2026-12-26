mod access_annotations_from_class_dict;
mod builtin_names;
mod class_with_mixed_type_vars;
mod dataclass_enum;
mod duplicate_entry_in_dunder_all;
mod if_key_in_dict_del;
mod in_empty_collection;
mod legacy_form_pytest_raises;
mod non_octal_permissions;
mod os_path_commonprefix;
mod starmap_zip;
mod unnecessary_round;
mod unused_unpacked_variable;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &access_annotations_from_class_dict::ACCESS_ANNOTATIONS_FROM_CLASS_DICT,
    &class_with_mixed_type_vars::CLASS_WITH_MIXED_TYPE_VARS,
    &dataclass_enum::DATACLASS_ENUM,
    &duplicate_entry_in_dunder_all::DUPLICATE_ENTRY_IN_DUNDER_ALL,
    &if_key_in_dict_del::IF_KEY_IN_DICT_DEL,
    &in_empty_collection::IN_EMPTY_COLLECTION,
    &legacy_form_pytest_raises::LEGACY_FORM_PYTEST_RAISES,
    &non_octal_permissions::NON_OCTAL_PERMISSIONS,
    &os_path_commonprefix::OS_PATH_COMMONPREFIX,
    &starmap_zip::STARMAP_ZIP,
    &unnecessary_round::UNNECESSARY_ROUND,
    &unused_unpacked_variable::UNUSED_UNPACKED_VARIABLE,
];
