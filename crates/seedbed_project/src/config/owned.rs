use crate::error::ProjectError;
use crate::pattern::PathPattern;

use super::paths;
use super::table::Table;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnedKind {
    DictKey,
    StringPrefix,
    Identifier,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Owned {
    pub kind: OwnedKind,
    pub value: String,
    pub owners: Vec<PathPattern>,
    pub within: Vec<PathPattern>,
}

pub(super) fn owned(seedbed: &Table<'_>) -> Result<Vec<Owned>, ProjectError> {
    seedbed.tables("owned")?.iter().map(row).collect()
}

fn row(table: &Table<'_>) -> Result<Owned, ProjectError> {
    table.allow_only(&["kind", "value", "owners", "within"])?;
    let kind = table.required("kind", table.string("kind")?)?;
    let kind = match kind.as_str() {
        "dict-key" => OwnedKind::DictKey,
        "string-prefix" => OwnedKind::StringPrefix,
        "identifier" => OwnedKind::Identifier,
        other => {
            return Err(table.invalid(
                "kind",
                other,
                "is not one of dict-key, string-prefix, identifier",
            ));
        }
    };
    Ok(Owned {
        kind,
        value: table.text("value")?,
        owners: entries(table, "owners")?,
        within: within(table)?,
    })
}

fn entries(table: &Table<'_>, key: &'static str) -> Result<Vec<PathPattern>, ProjectError> {
    table.filled(key)?;
    paths(table, key)
}

fn within(table: &Table<'_>) -> Result<Vec<PathPattern>, ProjectError> {
    if table.strings("within")?.is_none() {
        return Ok(Vec::new());
    }
    entries(table, "within")
}
