mod hashlib;
mod report;
mod usage;
mod usage_of;

use crate::rule::Rule;
pub(super) use usage_of::Usage;

pub(crate) const RULES: &[&Rule] = &[
    &usage::PICKLE,
    &usage::MARSHAL,
    &usage::INSECURE_HASH,
    &usage::INSECURE_CIPHER,
    &usage::INSECURE_CIPHER_MODE,
    &usage::MKTEMP,
    &usage::EVAL,
    &usage::MARK_SAFE,
    &usage::URL_OPEN,
    &usage::RANDOM,
    &usage::TELNET,
    &usage::XML_C_ELEMENT_TREE,
    &usage::XML_ELEMENT_TREE,
    &usage::XML_EXPAT_READER,
    &usage::XML_EXPAT_BUILDER,
    &usage::XML_SAX,
    &usage::XML_MINI_DOM,
    &usage::XML_PULL_DOM,
    &usage::FTP,
    &usage::UNVERIFIED_CONTEXT,
    &hashlib::HASHLIB_INSECURE_HASH_FUNCTION,
];
