use std::io::ErrorKind;
use std::path::Path;

use ignore::Match;
use ignore::gitignore::{Gitignore, GitignoreBuilder};

use crate::error::ProjectError;
use crate::files::read_file;

pub(crate) const IGNORE_FILE: &str = ".gitignore";
const POSIX_CLASSES: [&str; 12] = [
    "alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space",
    "upper", "xdigit",
];

pub(crate) struct Layer {
    matcher: Gitignore,
    above: Option<usize>,
}

#[derive(Default)]
pub(crate) struct Ignores {
    layers: Vec<Layer>,
    disregarded: bool,
}

impl Ignores {
    pub(crate) fn disregarded() -> Self {
        Self {
            layers: Vec::new(),
            disregarded: true,
        }
    }

    pub(crate) fn above(&mut self, project: &Path) -> Result<Option<usize>, ProjectError> {
        let repository = project.ancestors().position(is_repository);
        let mut folders: Vec<&Path> = project
            .ancestors()
            .skip(1)
            .take(repository.unwrap_or(0))
            .collect();
        folders.reverse();
        folders.into_iter().try_fold(None, |above, folder| {
            Ok(self.add(self.read(folder, above)?).or(above))
        })
    }

    pub(crate) fn read(
        &self,
        folder: &Path,
        above: Option<usize>,
    ) -> Result<Option<Layer>, ProjectError> {
        if self.disregarded {
            return Ok(None);
        }
        let path = folder.join(IGNORE_FILE);
        let text = match read_file(&path) {
            Ok(text) => text,
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
            Err(error) => {
                return Err(ProjectError::Unreadable {
                    path,
                    reason: error.to_string(),
                });
            }
        };
        let matcher = matcher(folder, &String::from_utf8_lossy(&text))?;
        Ok(Some(Layer { matcher, above }))
    }

    pub(crate) fn add(&mut self, layer: Option<Layer>) -> Option<usize> {
        self.layers.push(layer?);
        Some(self.layers.len() - 1)
    }

    pub(crate) fn ignores(
        &self,
        own: Option<&Layer>,
        above: Option<usize>,
        path: &Path,
        is_folder: bool,
    ) -> bool {
        let mut next = own.or_else(|| self.layer(above));
        while let Some(layer) = next {
            match layer.matcher.matched(path, is_folder) {
                Match::Ignore(_) => return true,
                Match::Whitelist(_) => return false,
                Match::None => next = self.layer(layer.above),
            }
        }
        false
    }

    fn layer(&self, at: Option<usize>) -> Option<&Layer> {
        self.layers.get(at?)
    }
}

fn is_repository(folder: &Path) -> bool {
    let git = folder.join(".git");
    git.is_file() || git.join("HEAD").symlink_metadata().is_ok()
}

pub(crate) fn literal_braces(pattern: &str) -> String {
    let characters: Vec<char> = pattern.chars().collect();
    let mut literal = String::with_capacity(pattern.len());
    let mut at = 0;
    let mut classes_close = true;
    while let Some(&character) = characters.get(at) {
        let mut end = at + 1;
        match character {
            '\\' => end += 1,
            '[' if classes_close => match class_end(&characters, at) {
                Some(closing) => end = closing + 1,
                None => classes_close = false,
            },
            '{' | '}' => literal.push('\\'),
            _ => {}
        }
        literal.extend(characters.iter().take(end).skip(at));
        at = end;
    }
    literal
}

fn class_end(characters: &[char], opening: usize) -> Option<usize> {
    let mut at = opening + 1;
    if matches!(characters.get(at), Some('!' | '^')) {
        at += 1;
    }
    if characters.get(at) == Some(&']') {
        at += 1;
    }
    loop {
        match characters.get(at)? {
            ']' => return Some(at),
            '[' => at += posix_length(characters.get(at..)?).unwrap_or(1),
            _ => at += 1,
        }
    }
}

fn posix_length(characters: &[char]) -> Option<usize> {
    let name = characters.strip_prefix(&['[', ':'])?;
    let length = name.iter().position(|character| *character == ':')?;
    let known: String = name.iter().take(length).collect();
    let closes = name.get(length + 1) == Some(&']');
    (closes && POSIX_CLASSES.contains(&known.as_str())).then_some(length + 4)
}

fn matcher(folder: &Path, text: &str) -> Result<Gitignore, ProjectError> {
    let mut builder = GitignoreBuilder::new(folder);
    for line in text.trim_start_matches('\u{feff}').split('\n') {
        let line = line.strip_suffix('\r').unwrap_or(line);
        drop(builder.add_line(None, &literal_braces(line)));
    }
    builder.build().map_err(|error| ProjectError::Walk {
        reason: error.to_string(),
    })
}
