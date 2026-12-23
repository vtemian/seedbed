#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PythonVersion {
    pub major: u32,
    pub minor: u32,
}

const OPERATORS: [&str; 8] = ["===", "~=", "==", "!=", "<=", ">=", "<", ">"];
const LOWER_BOUNDS: [&str; 5] = ["===", "~=", "==", ">=", ">"];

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
    let release = text.strip_prefix(operator)?.trim_start();
    let mut parts = release.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = match parts.next() {
        None | Some("*") => 0,
        Some(part) => leading_number(part)?,
    };
    Some(Clause {
        operator,
        version: PythonVersion { major, minor },
    })
}

fn leading_number(part: &str) -> Option<u32> {
    let end = part
        .find(|character: char| !character.is_ascii_digit())
        .unwrap_or(part.len());
    part.get(..end)?.parse().ok()
}
