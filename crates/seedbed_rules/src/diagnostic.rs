use std::mem::take;
use std::ops::{Deref, DerefMut};

use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::Position;

use crate::message::{Mark, Message};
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
    pub marks: Vec<Mark>,
    pub subject: Option<String>,
    pub fault: bool,
    pub(crate) named: Option<String>,
}

pub struct Diagnostics {
    rule: &'static Rule,
    found: Vec<Diagnostic>,
}

pub struct ProjectDiagnostics(Diagnostics);

impl Deref for ProjectDiagnostics {
    type Target = Diagnostics;

    fn deref(&self) -> &Diagnostics {
        &self.0
    }
}

impl DerefMut for ProjectDiagnostics {
    fn deref_mut(&mut self) -> &mut Diagnostics {
        &mut self.0
    }
}

impl ProjectDiagnostics {
    pub fn push_path_named<M: Into<Message>>(
        &mut self,
        path: &str,
        position: Position,
        subject: &str,
        message: M,
    ) {
        let found = self.0.found.len();
        self.push_path(path, position, message);
        if let Some(pushed) = self.0.found.get_mut(found) {
            pushed.subject = Some(subject.to_owned());
        }
    }

    pub fn push_path<M: Into<Message>>(&mut self, path: &str, position: Position, message: M) {
        let rule = self.0.rule.name;
        let message = message.into();
        self.0.found.push(Diagnostic {
            rule,
            path: PathId(usize::MAX),
            range: TextRange { start: 0, end: 0 },
            position,
            message: message.text,
            marks: message.marks,
            subject: None,
            fault: false,
            named: Some(path.to_owned()),
        });
    }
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

    pub(crate) fn as_project<F: FnOnce(&mut ProjectDiagnostics)>(&mut self, check: F) {
        let mut project = ProjectDiagnostics(Self {
            rule: self.rule,
            found: take(&mut self.found),
        });
        check(&mut project);
        self.found = project.0.found;
    }

    pub fn push<M: Into<Message>>(&mut self, file: &FileContext<'_>, node: NodeId, message: M) {
        self.push_range(&file.place, file.ast.range(node), message);
    }

    pub fn push_named<M: Into<Message>>(
        &mut self,
        file: &FileContext<'_>,
        node: NodeId,
        subject: &str,
        message: M,
    ) {
        self.push_range_named(&file.place, file.ast.range(node), subject, message);
    }

    pub fn push_range_named<M: Into<Message>>(
        &mut self,
        place: &Place<'_>,
        range: TextRange,
        subject: &str,
        message: M,
    ) {
        let found = self.found.len();
        self.push_range(place, range, message);
        if let Some(pushed) = self.found.get_mut(found) {
            pushed.subject = Some(subject.to_owned());
        }
    }

    pub(crate) fn push_range_within<M: Into<Message>>(
        &mut self,
        place: &Place<'_>,
        range: TextRange,
        subject: Option<&str>,
        message: M,
    ) {
        match subject {
            Some(subject) => self.push_range_named(place, range, subject, message),
            None => self.push_range(place, range, message),
        }
    }

    pub fn push_range<M: Into<Message>>(
        &mut self,
        place: &Place<'_>,
        range: TextRange,
        message: M,
    ) {
        if self.rule.exempt_roles.contains(&place.role) {
            return;
        }
        let message = message.into();
        self.found.push(Diagnostic {
            rule: self.rule.name,
            path: place.id,
            range,
            position: place.lines.position(range.start),
            message: message.text,
            marks: message.marks,
            subject: None,
            fault: false,
            named: None,
        });
    }
}
