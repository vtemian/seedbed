const IGNORED: [&str; 12] = [
    "setUp",
    "tearDown",
    "setUpClass",
    "tearDownClass",
    "setUpModule",
    "tearDownModule",
    "asyncSetUp",
    "asyncTearDown",
    "setUpTestData",
    "failureException",
    "longMessage",
    "maxDiff",
];

pub(super) fn is_ignored(name: &str) -> bool {
    IGNORED.contains(&name)
}

pub(super) fn is_lowercase(name: &str) -> bool {
    name.chars()
        .all(|letter| letter.is_lowercase() || !letter.is_alphabetic())
}

pub(super) fn is_cased_lowercase(name: &str) -> bool {
    !name.chars().any(char::is_uppercase) && name.chars().any(char::is_lowercase)
}

pub(super) fn is_cased_uppercase(name: &str) -> bool {
    !name.chars().any(char::is_lowercase) && name.chars().any(char::is_uppercase)
}

pub(super) fn is_camelcase(name: &str) -> bool {
    !is_cased_lowercase(name) && !is_cased_uppercase(name) && !name.contains('_')
}

pub(super) fn is_mixed_case(name: &str) -> bool {
    !is_cased_lowercase(name)
        && name
            .strip_prefix('_')
            .unwrap_or(name)
            .starts_with(char::is_lowercase)
}

pub(super) fn is_acronym(name: &str, short: &str) -> bool {
    name.chars()
        .filter(|letter| letter.is_uppercase())
        .eq(short.chars())
}
