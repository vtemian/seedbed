use std::io;
use std::mem::discriminant;
use std::sync::{Mutex, PoisonError};

use seedbed_typescript::full;
use seedbed_typescript::full::check_stack::{Cursor, Edge, Handle, Issue, Stack, View, walk};
use seedbed_typescript::full::checked::{ENUM_MEMBER_PRIVATE_NAME, Suite};
use seedbed_typescript::{Mode, Span};

const ENUM_ID: &str = "enum_member_check.private_name";

pub(super) fn registry() -> String {
    format!(r#"[["{ENUM_ID}",{ENUM_MEMBER_PRIVATE_NAME}]]"#)
}

fn issue(hit: Issue) -> io::Result<String> {
    let Issue {
        priority,
        span: Span { start, stop },
    } = hit;
    if priority != ENUM_MEMBER_PRIVATE_NAME {
        return Err(io::Error::other("unregistered syntax check priority"));
    }
    Ok(format!(r#"["{ENUM_ID}",[{start},{stop}],{priority}]"#))
}

fn span(file: &full::SourceFile, node: Handle) -> io::Result<String> {
    let Span { start, stop } = full::check_view::header(file, node)
        .ok_or(io::ErrorKind::InvalidData)?
        .span;
    Ok(format!("[{start},{stop}]"))
}

fn position(file: &full::SourceFile, node: Handle, path: &Stack) -> io::Result<String> {
    let range = span(file, node)?;
    let depth = path.depth();
    let edge = if let Some(frame) = path.ancestor(0) {
        let parent = span(file, frame.parent)?;
        format!("[{parent},{},{}]", frame.rest.slot, frame.role.0)
    } else {
        String::from("null")
    };
    Ok(format!("[{range},{depth},{edge}]"))
}

#[derive(Default)]
struct Log {
    hits: Vec<Issue>,
    visits: Vec<io::Result<String>>,
}

struct Recording<'a, V> {
    file: &'a full::SourceFile,
    suite: &'a V,
    log: Mutex<Log>,
}

impl<V: View> View for Recording<'_, V> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        self.suite.next(parent, cursor)
    }

    fn visit(&self, node: Handle, path: &Stack, best: Option<Issue>) -> Option<Issue> {
        let mut log = self.log.lock().unwrap_or_else(PoisonError::into_inner);
        log.visits.push(position(self.file, node, path));
        if let Some(hit) = self.suite.visit(node, path, None) {
            log.hits.push(hit);
        }
        drop(log);
        self.suite.visit(node, path, best)
    }
}

fn same_file(src: &[u8], raw: &full::SourceFile, checked: &full::SourceFile) -> io::Result<bool> {
    Ok(discriminant(&raw.kind()) == discriminant(&checked.kind())
        && discriminant(&raw.state().mode) == discriminant(&checked.state().mode)
        && discriminant(&raw.module()) == discriminant(&checked.module())
        && raw.reparse().as_ref().map(discriminant) == checked.reparse().as_ref().map(discriminant)
        && super::source_snapshot(src, raw)? == super::source_snapshot(src, checked)?)
}

pub(super) fn row(src: &[u8], mode: Mode, ext: &str) -> io::Result<String> {
    let kind = super::file_kind(ext)?;
    let parsed = full::parse_source_file(src, kind, 256)
        .map_err(|_| io::Error::other("expected raw source file for checked comparison"))?;
    if discriminant(&parsed.kind()) != discriminant(&kind)
        || discriminant(&parsed.state().mode) != discriminant(&mode)
    {
        return Err(io::Error::other("checked file changed suffix or mode"));
    }
    let suite = Suite::new(src, &parsed);
    let probe = Recording {
        file: &parsed,
        suite: &suite,
        log: Mutex::default(),
    };
    let best = walk(&probe, usize::MAX)
        .map_err(|_| io::Error::other("checked traversal capacity exceeded"))?;
    let first = best
        .map(issue)
        .transpose()?
        .unwrap_or_else(|| "null".into());
    let published = match full::checked::read(src, kind, 256, usize::MAX) {
        Ok(file) => {
            if !same_file(src, &parsed, &file)? {
                return Err(io::Error::other("checker changed the selected source file"));
            }
            String::from("null")
        }
        Err(full::checked::Error::Violation(hit)) => issue(hit)?,
        Err(full::checked::Error::File(_) | full::checked::Error::Capacity) => {
            return Err(io::Error::other("unexpected checked source failure"));
        }
    };
    if first != published {
        return Err(io::Error::other(
            "published check differs from recorded traversal",
        ));
    }
    let log = probe
        .log
        .into_inner()
        .map_err(|_| io::Error::other("poisoned check log"))?;
    let all = log
        .hits
        .into_iter()
        .map(issue)
        .collect::<io::Result<Vec<_>>>()?
        .join(",");
    let visits = log
        .visits
        .into_iter()
        .collect::<io::Result<Vec<_>>>()?
        .join(",");
    let indicator = super::file_indicator(parsed.state(), parsed.indicator())?;
    let reparsed = parsed.reparsed();
    let dynamic = parsed.possibly_contains_dynamic_import();
    let meta = parsed.possibly_contains_import_meta();
    let mut row = format!(
        "{{\"first\":{first},\"all\":[{all}],\"visits\":[{visits}],\
         \"reparsed\":{reparsed},\"indicator\":{indicator},\"hints\":[{dynamic},{meta}]}}"
    );
    super::super::append_trace(&mut row, parsed.trace())?;
    Ok(row)
}
