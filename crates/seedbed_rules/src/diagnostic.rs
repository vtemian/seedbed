use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::Position;

use crate::rule::Rule;
use crate::run::{FileContext, Place};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PathId(pub(crate) usize);

#[derive(Clone)]
pub struct Diagnostic {
    pub rule: &'static str,
    pub path: PathId,
    pub range: TextRange,
    pub position: Position,
    pub message: String,
    pub subject: Option<String>,
    pub fault: bool,
    pub(crate) named: Option<String>,
}

pub struct Diagnostics {
    rule: &'static Rule,
    found: Vec<Diagnostic>,
}

impl Diagnostics {
    pub(crate) fn of<F: FnOnce(&mut Self)>(rule: &'static Rule, check: F) -> Vec<Diagnostic> {
        let mut diagnostics = Self {
            rule,
            found: Vec::new(),
        };
        check(&mut diagnostics);
        diagnostics.found
    }

    pub fn push(&mut self, file: &FileContext<'_>, node: NodeId, message: String) {
        self.push_range(&file.place, file.ast.range(node), message);
    }

    pub fn push_named(
        &mut self,
        file: &FileContext<'_>,
        node: NodeId,
        subject: &str,
        message: String,
    ) {
        self.push_range_named(&file.place, file.ast.range(node), subject, message);
    }

    pub fn push_range_named(
        &mut self,
        place: &Place<'_>,
        range: TextRange,
        subject: &str,
        message: String,
    ) {
        let found = self.found.len();
        self.push_range(place, range, message);
        if let Some(pushed) = self.found.get_mut(found) {
            pushed.subject = Some(subject.to_owned());
        }
    }

    pub fn push_path(&mut self, path: &str, position: Position, message: String) {
        self.found.push(Diagnostic {
            rule: self.rule.name,
            path: PathId(usize::MAX),
            range: TextRange { start: 0, end: 0 },
            position,
            message,
            subject: None,
            fault: false,
            named: Some(path.to_owned()),
        });
    }

    pub fn push_range(&mut self, place: &Place<'_>, range: TextRange, message: String) {
        if self.rule.exempt_roles.contains(&place.role) {
            return;
        }
        self.found.push(Diagnostic {
            rule: self.rule.name,
            path: place.id,
            range,
            position: place.lines.position(range.start),
            message,
            subject: None,
            fault: false,
            named: None,
        });
    }
}
