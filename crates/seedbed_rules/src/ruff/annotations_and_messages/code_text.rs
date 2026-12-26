use seedbed_python::{TokenKind, tokenize};

const INDICATORS: [&str; 13] = [
    "(", ")", "[", "]", "{", "}", ":", "=", "%", "return", "break", "continue", "import",
];
const KEYWORDS: [&str; 36] = [
    "and", "as", "assert", "async", "await", "break", "case", "class", "continue", "def", "del",
    "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is",
    "lambda", "lazy", "match", "nonlocal", "not", "or", "pass", "raise", "return", "try", "type",
    "while", "with", "yield",
];
const STRING_PREFIXES: [&str; 34] = [
    "B", "BR", "Br", "F", "FR", "Fr", "R", "RB", "RF", "Rb", "Rf", "U", "b", "bR", "br", "f", "fR",
    "fr", "r", "rB", "rF", "rb", "rf", "u", "T", "TR", "Tr", "RT", "Rt", "t", "tR", "tr", "rT",
    "rt",
];
const PUNCTUATION: &str = "=+-*/%|^&@~:;<>,.()[]{}\\";

pub(super) fn has_an_indicator(code: &str) -> bool {
    INDICATORS.iter().any(|indicator| code.contains(indicator))
}

pub(super) fn has_adjacent_names(code: &str) -> bool {
    let mut rest = code;
    let mut after_name = false;
    while let Some(first) = rest.chars().next() {
        if first == '#' {
            return false;
        }
        if first == ' ' || first == '\t' || first == '\x0c' || first == '\\' {
            rest = rest.get(1..).unwrap_or_default();
            continue;
        }
        if is_name_start(first) {
            let end = name_end(rest);
            let (word, after) = rest.split_at(end);
            let is_prefix = STRING_PREFIXES.contains(&word) && after.starts_with(['"', '\'']);
            let is_name = !KEYWORDS.contains(&word) && !is_prefix;
            if is_name && after_name {
                return true;
            }
            if is_prefix {
                return false;
            }
            after_name = is_name;
            rest = after;
            continue;
        }
        let is_not_equal = rest.starts_with("!=");
        if !is_not_equal && !PUNCTUATION.contains(first) {
            return false;
        }
        after_name = false;
        rest = rest
            .get(if is_not_equal { 2 } else { 1 }..)
            .unwrap_or_default();
    }
    false
}

fn name_end(rest: &str) -> usize {
    let mut characters = rest.char_indices().skip(1);
    let after = characters.find(|(_, one)| !is_name_part(*one));
    after.map_or(rest.len(), |(at, _)| at)
}

fn is_name_start(one: char) -> bool {
    if one.is_ascii() {
        return one.is_ascii_alphabetic() || one == '_';
    }
    lexes_as_one_name(&one.to_string())
}

fn is_name_part(one: char) -> bool {
    if one.is_ascii() {
        return one.is_ascii_alphanumeric() || one == '_';
    }
    lexes_as_one_name(&format!("a{one}"))
}

fn lexes_as_one_name(word: &str) -> bool {
    tokenize(word.as_bytes()).is_ok_and(|tokens| {
        tokens
            .first()
            .is_some_and(|token| token.kind == TokenKind::Name && token.range.end == word.len())
    })
}

pub(super) fn is_allowed_comment(code: &str) -> bool {
    let first = code.split([' ', ':', '(']).next().unwrap_or_default();
    matches!(first, "TODO" | "FIXME" | "XXX") || is_a_directive(code) || has_a_numbered_hash(code)
}

fn has_a_numbered_hash(code: &str) -> bool {
    code.split('#')
        .skip(1)
        .any(|after| after.starts_with(char::is_numeric))
}

fn is_a_directive(code: &str) -> bool {
    let after = |prefix: &str| code.strip_prefix(prefix).map(str::trim_start);
    let starts = |rest: Option<&str>, words: &[&str]| {
        rest.is_some_and(|rest| words.iter().any(|word| rest.starts_with(word)))
    };
    [
        "pyright",
        "pyrefly",
        "mypy:",
        "SPDX-License-Identifier:",
        "region",
        "endregion",
    ]
    .iter()
    .any(|prefix| code.starts_with(prefix))
        || starts(
            after("ruff").and_then(|rest| rest.strip_prefix(':').map(str::trim_start)),
            &["disable", "enable", "ignore", "file-ignore"],
        )
        || starts(after("type:"), &["ignore"])
        || starts(after("ty:"), &["ignore"])
        || starts(after("fmt:"), &["on", "off", "skip"])
        || is_a_directive_in_any_case(&code.to_ascii_lowercase())
        || is_a_language_hint(code)
}

fn is_a_directive_in_any_case(code: &str) -> bool {
    let is_isort = code.strip_prefix("isort:").is_some_and(|rest| {
        let rest = rest.trim_start();
        ["on", "off", "skip", "split", "dont-add-imports"]
            .iter()
            .any(|word| rest.starts_with(word))
    });
    ["noqa", "pylint", "nosec"]
        .iter()
        .any(|prefix| code.starts_with(prefix))
        || is_isort
        || is_an_encoding(code)
}

fn is_an_encoding(code: &str) -> bool {
    let code = code.strip_prefix("en").unwrap_or(code);
    let Some(rest) = code.strip_prefix("coding") else {
        return false;
    };
    let Some(name) = rest.strip_prefix([':', '=']) else {
        return false;
    };
    let name = name.trim_start_matches([' ', '\t']);
    name.starts_with(is_identifier_of_a_hint)
}

fn is_a_language_hint(code: &str) -> bool {
    let name = code.strip_prefix("language=");
    name.is_some_and(|name| name.starts_with(is_identifier_of_a_hint))
}

fn is_identifier_of_a_hint(one: char) -> bool {
    one.is_ascii_alphanumeric() || matches!(one, '-' | '_' | '.')
}

pub(super) fn is_a_known_opening(code: &str) -> bool {
    is_a_clause(code)
        || is_a_dictionary_entry(code)
        || is_an_assignment_left_open(code)
        || is_only_brackets(code)
}

fn is_a_clause(code: &str) -> bool {
    let colon_after = |keyword: &str| {
        code.strip_prefix(keyword)
            .is_some_and(|rest| rest.trim_start().starts_with(':'))
    };
    let colon_later = |keyword: &str| {
        code.strip_prefix(keyword)
            .is_some_and(|rest| rest.starts_with(char::is_whitespace) && rest.contains(':'))
    };
    colon_after("else")
        || colon_after("try")
        || colon_after("finally")
        || colon_later("elif")
        || colon_later("case")
        || code
            .strip_prefix("except")
            .is_some_and(|rest| rest.contains(':'))
}

fn ends_the_line(rest: &str) -> bool {
    let rest = rest.trim_start();
    rest.is_empty() || rest.starts_with('#')
}

fn after_word(code: &str) -> Option<&str> {
    let rest = code.trim_start_matches(|one: char| one.is_alphanumeric() || one == '_');
    (rest.len() < code.len()).then_some(rest)
}

fn is_a_dictionary_entry(code: &str) -> bool {
    let entry = code
        .strip_prefix(['\'', '"'])
        .and_then(after_word)
        .and_then(|rest| rest.strip_prefix(['\'', '"']))
        .and_then(|rest| rest.trim_start().strip_prefix(':'));
    let Some(value) = entry else {
        return false;
    };
    value
        .char_indices()
        .skip(1)
        .any(|(at, one)| matches!(one, ',' | '{') && value.get(at + 1..).is_some_and(ends_the_line))
}

fn is_an_assignment_left_open(code: &str) -> bool {
    let mut rest = code.strip_prefix(['(', '[']).map_or(code, str::trim_start);
    loop {
        let Some(after) = after_word(rest) else {
            return false;
        };
        rest = after.trim_start();
        let Some(more) = rest.strip_prefix(',') else {
            break;
        };
        rest = more.trim_start();
    }
    let rest = rest.strip_prefix([')', ']']).map_or(rest, str::trim_start);
    let Some(value) = rest.strip_prefix('=') else {
        return false;
    };
    value
        .match_indices(['(', '[', '{'])
        .any(|(at, _)| value.get(at + 1..).is_some_and(ends_the_line))
}

fn is_only_brackets(code: &str) -> bool {
    let is_bracket = |one: char| "()[]{}".contains(one) || one.is_whitespace();
    let rest = code.trim_start_matches(is_bracket);
    rest.len() < code.len() && (rest.is_empty() || rest.starts_with('#'))
}
