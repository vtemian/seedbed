use std::fs;
use std::io::{self, ErrorKind};
use std::path::Path;

pub fn read_file(path: &Path) -> io::Result<Vec<u8>> {
    let kind = fs::symlink_metadata(path)?.file_type();
    if kind.is_symlink() {
        return Err(io::Error::other(
            "is a symbolic link, which seedbed does not follow",
        ));
    }
    if !kind.is_file() {
        return Err(io::Error::other(
            "is not a regular file, which seedbed does not read",
        ));
    }
    fs::read(path)
}

pub fn read_text(path: &Path) -> io::Result<String> {
    String::from_utf8(read_file(path)?)
        .map_err(|error| io::Error::new(ErrorKind::InvalidData, error.utf8_error()))
}
