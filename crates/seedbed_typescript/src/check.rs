use crate::text::Span;
use crate::tree::walk::{Event, Walk};
use crate::tree::{Arena, Items, NodeId, NodeKind, Tree};

#[derive(Clone, Copy)]
pub enum CheckError {
    DuplicateJsxAttribute { offset: usize },
    InvalidTree,
    InvalidSpan,
}

fn earlier(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    let Some(x) = a else {
        return b;
    };
    let Some(y) = b else {
        return a;
    };
    if x <= y { a } else { b }
}

fn attribute_name(src: &[u8], arena: &Arena, id: NodeId) -> Result<Option<Span>, CheckError> {
    let Some(attr) = arena.node(id) else {
        return Err(CheckError::InvalidTree);
    };
    let NodeKind::JsxAttribute { name, .. } = attr.kind else {
        return Ok(None);
    };
    let Some(key) = arena.node(name) else {
        return Err(CheckError::InvalidTree);
    };
    let span = key.span;
    if span.start > span.stop || span.stop > src.len() {
        return Err(CheckError::InvalidSpan);
    }
    Ok(Some(span))
}

pub(crate) fn same_name(src: &[u8], a: Span, b: Span) -> bool {
    src[a.start..a.stop] == src[b.start..b.stop]
}

fn seen(
    src: &[u8],
    arena: &Arena,
    attrs: &Items,
    limit: usize,
    key: Span,
) -> Result<bool, CheckError> {
    let mut i = 0;
    while i < limit {
        if let Some(prev) = attribute_name(src, arena, attrs.values[i])?
            && same_name(src, prev, key)
        {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}

fn duplicate_at(
    src: &[u8],
    arena: &Arena,
    attrs: &Items,
    i: usize,
) -> Result<Option<usize>, CheckError> {
    let Some(key) = attribute_name(src, arena, attrs.values[i])? else {
        return Ok(None);
    };
    if seen(src, arena, attrs, i, key)? {
        Ok(Some(key.start))
    } else {
        Ok(None)
    }
}

fn check_duplicate_jsx_attribute(
    src: &[u8],
    arena: &Arena,
    id: NodeId,
) -> Result<Option<usize>, CheckError> {
    let Some(node) = arena.node(id) else {
        return Err(CheckError::InvalidTree);
    };
    let NodeKind::JsxAttributes { properties } = &node.kind else {
        return Ok(None);
    };
    let mut best = None;
    let mut i = 0;
    while i < properties.values.len() {
        let candidate = duplicate_at(src, arena, properties, i)?;
        best = earlier(best, candidate);
        i += 1;
    }
    Ok(best)
}

pub fn check(src: &[u8], file: &Tree) -> Result<(), CheckError> {
    let mut walk = Walk::from_root(file.root);
    let mut best = None;
    loop {
        match walk.next(&file.arena) {
            Ok(Some(Event::Enter(id))) => {
                let candidate = check_duplicate_jsx_attribute(src, &file.arena, id)?;
                best = earlier(best, candidate);
            }
            Ok(Some(Event::Leave(_))) => {}
            Ok(None) => break,
            Err(_) => return Err(CheckError::InvalidTree),
        }
    }
    match best {
        Some(offset) => Err(CheckError::DuplicateJsxAttribute { offset }),
        None => Ok(()),
    }
}
