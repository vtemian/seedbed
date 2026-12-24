use super::check_stack::Handle;
use super::check_view::{Header, child, field, header};
use super::source_file::SourceFile;

pub(crate) fn locate(file: &SourceFile, node: Handle, role: usize) -> Option<usize> {
    let mut slot = 0;
    while let Some(entry) = field(file, node, slot) {
        if entry.role.0 == role {
            return Some(slot);
        }
        slot += 1;
    }
    None
}

pub(crate) fn first(file: &SourceFile, node: Handle, role: usize) -> Option<Handle> {
    if let Some(slot) = locate(file, node, role) {
        return child(file, node, slot, 0);
    }
    None
}

pub(crate) fn read(file: &SourceFile, node: Handle, role: usize) -> Option<Header> {
    if let Some(h) = first(file, node, role) {
        return header(file, h);
    }
    None
}
