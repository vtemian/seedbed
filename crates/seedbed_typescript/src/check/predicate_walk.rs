use alloc::boxed::Box;

use super::parameter_check::{element, pattern};
use super::reserved_type_name::decoded;
use super::tuple::{Work, release};
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, present_equal};
use crate::parser::full::check_stack::{Cursor, Handle};
use crate::parser::full::check_view::{header, next};
use crate::parser::full::roles::first;

fn selected(elements: bool, role: usize) -> bool {
    if elements { role == 47 } else { role == 4 }
}

fn search(src: &[u8], file: &SourceFile, key: Key, mut work: Work) -> bool {
    loop {
        work = match work {
            Work::End => return false,
            Work::Visit(node, tail) => {
                let Some(info) = header(file, node) else {
                    release(*tail);
                    return false;
                };
                if present_equal(src, Some(key), decoded(src, &info)) {
                    release(*tail);
                    return true;
                }
                let cursor = Cursor { slot: 0, item: 0 };
                if pattern(info.tag) {
                    Work::Children(node, cursor, true, tail)
                } else if element(info.tag) {
                    Work::Children(node, cursor, false, tail)
                } else {
                    *tail
                }
            }
            Work::Children(node, cursor, elements, tail) => match next(file, node, cursor) {
                None => *tail,
                Some(edge) => {
                    let later = Work::Children(node, edge.rest, elements, tail);
                    if selected(elements, edge.role.0) {
                        Work::Visit(edge.child, Box::new(later))
                    } else {
                        later
                    }
                }
            },
        };
    }
}

pub(super) fn binding(src: &[u8], file: &SourceFile, key: Key, param: Handle) -> bool {
    if let Some(name) = first(file, param, 4)
        && let Some(head) = header(file, name)
        && pattern(head.tag)
    {
        return search(src, file, key, Work::Visit(name, Box::new(Work::End)));
    }
    false
}
