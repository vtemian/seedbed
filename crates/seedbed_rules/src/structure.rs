pub(crate) mod banned_imports;
mod bases;
pub(crate) mod classes;
mod function;
pub(crate) mod guarded_awaits;
pub(crate) mod import_contracts;
pub(crate) mod indirection;
mod inlined;
pub(crate) mod one_liners;
pub(crate) mod owned_literals;
pub(crate) mod route_modules;
pub(crate) mod secret_registration;
pub(crate) mod shared_fan_in;
pub(crate) mod short_functions;
pub(crate) mod unused;
pub(crate) mod vocabulary;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &banned_imports::BANNED_IMPORTS,
    &classes::CLASSES,
    &guarded_awaits::GUARDED_AWAITS,
    &import_contracts::IMPORT_CONTRACTS,
    &indirection::INDIRECTION,
    &one_liners::ONE_LINERS,
    &owned_literals::OWNED_LITERALS,
    &route_modules::ROUTE_MODULES,
    &secret_registration::SECRET_REGISTRATION,
    &shared_fan_in::SHARED_FAN_IN,
    &short_functions::SHORT_FUNCTIONS,
    &unused::UNUSED,
    &vocabulary::VOCABULARY,
];
