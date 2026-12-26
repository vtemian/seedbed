mod compound;
mod imports;
mod invalid_escape;
mod line_too_long;
mod physical;

use crate::rule::Rule;

pub(crate) const RULES: &[&Rule] = &[
    &compound::MULTIPLE_STATEMENTS_ON_ONE_LINE_COLON,
    &compound::MULTIPLE_STATEMENTS_ON_ONE_LINE_SEMICOLON,
    &compound::USELESS_SEMICOLON,
    &imports::MULTIPLE_IMPORTS_ON_ONE_LINE,
    &imports::MODULE_IMPORT_NOT_AT_TOP_OF_FILE,
    &invalid_escape::INVALID_ESCAPE_SEQUENCE,
    &line_too_long::LINE_TOO_LONG,
    &physical::MIXED_SPACES_AND_TABS,
    &physical::TAB_INDENTATION,
    &physical::TRAILING_WHITESPACE,
    &physical::MISSING_NEWLINE_AT_END_OF_FILE,
    &physical::BLANK_LINE_WITH_WHITESPACE,
];
