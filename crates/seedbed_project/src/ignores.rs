use std::io::ErrorKind;
use std::path::Path;

use ignore::Match;
use ignore::gitignore::{Gitignore, GitignoreBuilder};

use crate::error::ProjectError;
use crate::files::read_file;

struct Layer {
    matcher: Gitignore,
    above: Option<usize>,
}

#[derive(Default)]
pub(crate) struct Ignores {
    layers: Vec<Layer>,
}

impl Ignores {
    pub(crate) fn above(&mut self, project: &Path) -> Result<Option<usize>, ProjectError> {
        let repository = project
            .ancestors()
            .position(|folder| folder.join(".git").symlink_metadata().is_ok());
        let mut folders: Vec<&Path> = project
            .ancestors()
            .skip(1)
            .take(repository.unwrap_or(0))
            .collect();
        folders.reverse();
        folders
            .into_iter()
            .try_fold(None, |layer, folder| self.enter(folder, layer))
    }

    pub(crate) fn enter(
        &mut self,
        folder: &Path,
        above: Option<usize>,
    ) -> Result<Option<usize>, ProjectError> {
        let path = folder.join(".gitignore");
        let text = match read_file(&path) {
            Ok(text) => text,
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(above),
            Err(error) => {
                return Err(ProjectError::Unreadable {
                    path,
                    reason: error.to_string(),
                });
            }
        };
        let matcher = matcher(folder, &String::from_utf8_lossy(&text))?;
        self.layers.push(Layer { matcher, above });
        Ok(Some(self.layers.len() - 1))
    }

    pub(crate) fn ignores(&self, from: Option<usize>, path: &Path, is_folder: bool) -> bool {
        let mut next = from;
        while let Some(layer) = next.and_then(|at| self.layers.get(at)) {
            match layer.matcher.matched(path, is_folder) {
                Match::Ignore(_) => return true,
                Match::Whitelist(_) => return false,
                Match::None => next = layer.above,
            }
        }
        false
    }
}

fn matcher(folder: &Path, text: &str) -> Result<Gitignore, ProjectError> {
    let mut builder = GitignoreBuilder::new(folder);
    for line in text.trim_start_matches('\u{feff}').lines() {
        drop(builder.add_line(None, line));
    }
    builder.build().map_err(|error| ProjectError::Walk {
        reason: error.to_string(),
    })
}
