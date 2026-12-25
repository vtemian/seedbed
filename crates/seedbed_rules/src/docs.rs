use seedbed_project::{listed_files, read_text};
use seedbed_python_ast::Position;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::Rule;
use crate::run::ProjectContext;

pub(crate) mod decision_records;
pub(crate) mod doc_paths;
mod markdown;
mod markup;
pub(crate) mod scripts_index;
mod standard_library;
pub(crate) mod template_markup;

pub(crate) const RULES: &[&Rule] = &[
    &decision_records::DECISION_RECORDS,
    &doc_paths::DOC_PATHS,
    &scripts_index::SCRIPTS_INDEX,
    &template_markup::TEMPLATE_MARKUP,
];

const PYPROJECT: &str = "pyproject.toml";
const WHOLE_FILE: Position = Position { line: 0, column: 0 };

fn files_within(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
    within: &str,
) -> Vec<String> {
    match listed_files(context.root, context.config, within) {
        Ok(listing) => {
            for (folder, reason) in listing.unreadable {
                found.push_path(&folder, WHOLE_FILE, format!("cannot be read: {reason}"));
            }
            listing.files
        }
        Err(error) => {
            found.push_path(PYPROJECT, WHOLE_FILE, error.to_string());
            Vec::new()
        }
    }
}

fn is_child_of(path: &str, folder: &str) -> bool {
    path.strip_prefix(folder)
        .and_then(|rest| rest.strip_prefix('/'))
        .is_some_and(|name| !name.contains('/'))
}

fn name_of(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

fn text_of(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
    path: &str,
) -> Option<String> {
    match read_text(&context.root.join(path)) {
        Ok(text) => Some(text),
        Err(error) => {
            found.push_path(path, WHOLE_FILE, format!("cannot be read: {error}"));
            None
        }
    }
}
