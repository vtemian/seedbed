use crate::error::ProjectError;

use super::table::Table;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guarded {
    pub first: Vec<String>,
    pub second: Vec<String>,
    pub decorator: String,
}

pub(super) fn guarded(seedbed: &Table<'_>) -> Result<Vec<Guarded>, ProjectError> {
    seedbed.tables("guarded")?.iter().map(row).collect()
}

fn row(table: &Table<'_>) -> Result<Guarded, ProjectError> {
    table.allow_only(&["first", "second", "decorator"])?;
    Ok(Guarded {
        first: table.filled("first")?,
        second: table.filled("second")?,
        decorator: table.text("decorator")?,
    })
}
