#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PythonVersion {
    pub major: u32,
    pub minor: u32,
}

const OPERATORS: [&str; 8] = ["===", "~=", "==", "!=", "<=", ">=", "<", ">"];
const LOWER_BOUNDS: [&str; 5] = ["===", "~=", "==", ">=", ">"];
const SEPARATORS: [char; 3] = ['.', '-', '_'];
const PRE_LABELS: [&str; 8] = ["alpha", "a", "beta", "b", "preview", "pre", "rc", "c"];
const POST_LABELS: [&str; 3] = ["post", "rev", "r"];
const DEV_LABELS: [&str; 1] = ["dev"];

struct Clause {
    operator: &'static str,
    version: PythonVersion,
}

pub(super) enum Specifier {
    Invalid,
    Unbounded,
    From(PythonVersion),
}

pub(super) fn specifier(text: &str) -> Specifier {
    let clauses: Option<Vec<Clause>> = text
        .split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .map(clause)
        .collect();
    let Some(clauses) = clauses else {
        return Specifier::Invalid;
    };
    clauses
        .into_iter()
        .filter(|clause| LOWER_BOUNDS.contains(&clause.operator))
        .map(|clause| clause.version)
        .max()
        .map_or(Specifier::Unbounded, Specifier::From)
}

fn clause(text: &str) -> Option<Clause> {
    let operator = OPERATORS
        .into_iter()
        .find(|operator| text.starts_with(operator))?;
    let written = text.strip_prefix(operator)?.trim_start();
    let written = written.strip_prefix(['v', 'V']).unwrap_or(written);
    let (version, suffix) = release(written)?;
    suffix_fits(operator, &suffix.to_ascii_lowercase()).then_some(Clause { operator, version })
}

fn release(text: &str) -> Option<(PythonVersion, &str)> {
    let (major, mut rest) = number(text)?;
    let mut minor = None;
    while let Some((part, after)) = rest.strip_prefix('.').and_then(number) {
        minor = minor.or(Some(part));
        rest = after;
    }
    let version = PythonVersion {
        major,
        minor: minor.unwrap_or(0),
    };
    Some((version, rest))
}

fn number(text: &str) -> Option<(u32, &str)> {
    let rest = text.trim_start_matches(|character: char| character.is_ascii_digit());
    let digits = text.strip_suffix(rest)?;
    Some((digits.parse().ok()?, rest))
}

fn suffix_fits(operator: &str, suffix: &str) -> bool {
    if suffix == ".*" {
        return operator == "==" || operator == "!=";
    }
    let (public, local) = match suffix.split_once('+') {
        Some((public, local)) => (public, Some(local)),
        None => (suffix, None),
    };
    let local_fits =
        local.is_none_or(|local| matches!(operator, "==" | "!=" | "===") && is_local_label(local));
    let rest = after_segment(public, &PRE_LABELS).unwrap_or(public);
    let rest = after_post(rest).unwrap_or(rest);
    let rest = after_segment(rest, &DEV_LABELS).unwrap_or(rest);
    local_fits && rest.is_empty()
}

fn after_post(text: &str) -> Option<&str> {
    match text.strip_prefix('-').and_then(number) {
        Some((_, rest)) => Some(rest),
        None => after_segment(text, &POST_LABELS),
    }
}

fn after_segment<'text>(text: &'text str, labels: &[&str]) -> Option<&'text str> {
    let unseparated = text.strip_prefix(SEPARATORS).unwrap_or(text);
    let rest = labels
        .iter()
        .find_map(|label| unseparated.strip_prefix(label))?;
    let numbered = rest.strip_prefix(SEPARATORS).unwrap_or(rest);
    Some(number(numbered).map_or(rest, |(_, after)| after))
}

fn is_local_label(local: &str) -> bool {
    local.split(SEPARATORS).all(|part| {
        !part.is_empty()
            && part
                .chars()
                .all(|character| character.is_ascii_alphanumeric())
    })
}
