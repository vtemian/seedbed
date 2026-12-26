use std::collections::HashSet;

use seedbed_python::{TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTIPLE_STATEMENTS_ON_ONE_LINE_COLON: Rule = Rule {
    name: "multiple-statements-on-one-line-colon",
    summary: "a statement after the colon of a compound statement",
    advice: "put it on its own line",
    origin: Origin::Ruff("E701"),
    exempt_roles: &[],
    check: Check::File(colons),
};

pub(super) const MULTIPLE_STATEMENTS_ON_ONE_LINE_SEMICOLON: Rule = Rule {
    name: "multiple-statements-on-one-line-semicolon",
    summary: "two statements joined by a semicolon",
    advice: "put each on its own line",
    origin: Origin::Ruff("E702"),
    exempt_roles: &[],
    check: Check::File(semicolons),
};

pub(super) const USELESS_SEMICOLON: Rule = Rule {
    name: "useless-semicolon",
    summary: "a semicolon that ends a line",
    advice: "delete it",
    origin: Origin::Ruff("E703"),
    exempt_roles: &[],
    check: Check::File(useless),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Joint {
    Colon,
    Semicolon,
    Useless,
}

#[derive(Default)]
struct Line {
    nesting: usize,
    compound: bool,
    colon: Option<TextRange>,
    semicolon: Option<TextRange>,
    ellipsis_allowed: bool,
}

fn colons(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "multiple statements on one line (colon)";
    report(file, (Joint::Colon, message), found);
}

fn semicolons(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.ast.source().contains(';') {
        let message = "multiple statements on one line (semicolon)";
        report(file, (Joint::Semicolon, message), found);
    }
}

fn useless(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.ast.source().contains(';') {
        let message = "statement ends with an unnecessary semicolon";
        report(file, (Joint::Useless, message), found);
    }
}

fn report(file: &FileContext<'_>, (joint, message): (Joint, &str), found: &mut Diagnostics) {
    let soft = soft_keywords(file.ast);
    let mut line = Line::default();
    for token in file.ast.tokens() {
        let is_soft = token.kind == TokenKind::Name && soft.contains(&token.range.start);
        for (kind, range) in line.read(token.kind, token.range, is_soft) {
            if kind == joint {
                found.push_range(&file.place, range, message.to_owned());
            }
        }
    }
}

fn soft_keywords(ast: &Ast) -> HashSet<usize> {
    let clauses = ast.of_kinds(&[NodeType::Match, NodeType::MatchCase]);
    clauses.map(|clause| ast.range(clause).start).collect()
}

impl Line {
    fn read(
        &mut self,
        kind: TokenKind,
        range: TextRange,
        is_soft: bool,
    ) -> impl Iterator<Item = (Joint, TextRange)> + use<> {
        let mut joints = [None, None];
        if kind == TokenKind::Ellipsis && self.ellipsis_allowed {
            self.ellipsis_allowed = false;
            return joints.into_iter().flatten();
        }
        self.nest(kind);
        if self.nesting == 0 {
            joints = self.join(kind, range);
            self.open(kind, is_soft);
        }
        joints.into_iter().flatten()
    }

    fn nest(&mut self, kind: TokenKind) {
        if kind == TokenKind::Lpar || kind == TokenKind::Lsqb || kind == TokenKind::Lbrace {
            self.nesting += 1;
        } else if kind == TokenKind::Rpar || kind == TokenKind::Rsqb || kind == TokenKind::Rbrace {
            self.nesting = self.nesting.saturating_sub(1);
        }
    }

    fn join(&mut self, kind: TokenKind, range: TextRange) -> [Option<(Joint, TextRange)>; 2] {
        if kind == TokenKind::Newline {
            let useless = self.semicolon.map(|semicolon| (Joint::Useless, semicolon));
            *self = Self::default();
            return [useless, None];
        }
        if kind == TokenKind::Colon {
            if self.compound {
                self.colon = Some(range);
                self.ellipsis_allowed = true;
            }
        } else if kind == TokenKind::Semi {
            self.semicolon = Some(range);
            self.ellipsis_allowed = false;
        } else if !is_layout(kind) {
            return self.follow();
        }
        [None, None]
    }

    fn follow(&mut self) -> [Option<(Joint, TextRange)>; 2] {
        let semicolon = self.semicolon.take();
        let colon = self.colon.take();
        if semicolon.is_some() || colon.is_some() {
            self.ellipsis_allowed = false;
        }
        if colon.is_some() {
            self.compound = false;
        }
        [
            semicolon.map(|range| (Joint::Semicolon, range)),
            colon.map(|range| (Joint::Colon, range)),
        ]
    }

    fn open(&mut self, kind: TokenKind, is_soft: bool) {
        if kind == TokenKind::KwLambda {
            self.colon = None;
            self.compound = false;
        } else if is_soft || is_clause(kind) {
            self.compound = true;
        }
    }
}

fn is_layout(kind: TokenKind) -> bool {
    kind == TokenKind::Comment
        || kind == TokenKind::Indent
        || kind == TokenKind::Dedent
        || kind == TokenKind::NonLogicalNewline
        || kind == TokenKind::ByteOrderMark
}

fn is_clause(kind: TokenKind) -> bool {
    kind == TokenKind::KwIf
        || kind == TokenKind::KwWhile
        || kind == TokenKind::KwFor
        || kind == TokenKind::KwTry
        || kind == TokenKind::KwExcept
        || kind == TokenKind::KwFinally
        || kind == TokenKind::KwElif
        || kind == TokenKind::KwElse
        || kind == TokenKind::KwClass
        || kind == TokenKind::KwWith
}
