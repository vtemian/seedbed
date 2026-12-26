use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange, Token, TokenKind};
use seedbed_python_ast::{Ast, Field};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SUPPRESSION: Rule = Rule {
    name: "invalid-formatter-suppression-comment",
    summary: "a formatter suppression comment that has no effect",
    advice: "move it to where a statement starts or ends, or drop it",
    origin: Origin::Ruff("RUF028"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Off,
    On,
    Skip,
}

#[derive(Clone, Copy)]
struct Suppression {
    kind: Kind,
    range: TextRange,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    Expression,
    Decorator,
    Statement,
    Elif,
    Else,
    Handler,
    Case,
}

#[derive(Clone, Copy)]
struct Node {
    start: usize,
    end: usize,
    tag: Tag,
    id: NodeId,
}

impl Node {
    fn is(self, tag: Tag, id: NodeId) -> bool {
        self.tag == tag && self.id.0 == id.0
    }
}

enum Child {
    One(Node),
    Body(Vec<Node>),
}

enum Step {
    Visit(Node),
    Body(Vec<Node>),
    Leave(Node),
    Precede(Node),
}

#[derive(Clone, Copy)]
struct Around {
    enclosing: Option<Node>,
    preceding: Option<Node>,
    following: Option<Node>,
}

struct Walk<'file> {
    ast: &'file Ast,
    comments: Vec<Suppression>,
    next: usize,
    parents: Vec<Node>,
    preceding: Option<Node>,
    steps: Vec<Step>,
    ignored: Vec<(TextRange, &'static str)>,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    if !source.contains("fmt:") && !source.contains("yapf:") {
        return;
    }
    let comments = suppressions(file.ast);
    if comments.is_empty() {
        return;
    }
    let mut walk = Walk {
        ast: file.ast,
        comments,
        next: 0,
        parents: Vec::new(),
        preceding: None,
        steps: Vec::new(),
        ignored: Vec::new(),
    };
    let root = file.ast.root();
    let body = walk.statements(file.ast.children(root));
    walk.steps.push(Step::Body(body));
    walk.run();
    for (range, reason) in walk.ignored {
        let message = format!("this suppression comment is ignored because {reason}");
        found.push_range(&file.place, range, message);
    }
}

fn suppressions(ast: &Ast) -> Vec<Suppression> {
    ast.tokens()
        .iter()
        .filter(|token| token.kind == TokenKind::Comment)
        .filter_map(|token| {
            let kind = kind_of(ast.text(token.range))?;
            Some(Suppression {
                kind,
                range: token.range,
            })
        })
        .collect()
}

fn kind_of(comment: &str) -> Option<Kind> {
    let trimmed = trim(comment.strip_prefix('#').unwrap_or(comment));
    let found = if let Some(command) = trimmed.strip_prefix("fmt:") {
        kind_of_command(command, ["off", "on", "skip"])
    } else {
        trimmed
            .strip_prefix("yapf:")
            .and_then(|command| kind_of_command(command, ["disable", "enable", "skip"]))
            .filter(|kind| *kind != Kind::Skip)
    };
    let is_skip = |segment: &str| {
        trim(segment)
            .strip_prefix("fmt:")
            .is_some_and(|command| command.trim_start() == "skip")
    };
    found.or_else(|| comment.split('#').any(is_skip).then_some(Kind::Skip))
}

fn kind_of_command(command: &str, words: [&str; 3]) -> Option<Kind> {
    let command = command.trim_start();
    [Kind::Off, Kind::On, Kind::Skip]
        .into_iter()
        .zip(words)
        .find_map(|(kind, word)| (word == command).then_some(kind))
}

fn trim(text: &str) -> &str {
    text.trim_matches([' ', '\t', '\x0c'])
}

fn indentation(source: &str, offset: usize) -> Option<usize> {
    let before = source.get(..offset).unwrap_or_default();
    let start = before.rfind(['\n', '\r']).map_or(0, |at| at + 1);
    let line = before.get(start..).unwrap_or_default();
    let line = line.strip_prefix('\u{feff}').unwrap_or(line);
    line.chars()
        .all(|character| matches!(character, ' ' | '\t' | '\x0c'))
        .then_some(line.len())
}

impl Walk<'_> {
    fn run(&mut self) {
        while let Some(step) = self.steps.pop() {
            match step {
                Step::Visit(node) => self.enter(node),
                Step::Body(body) => self.body(body),
                Step::Leave(node) => self.leave(node),
                Step::Precede(node) => self.preceding = Some(node),
            }
        }
    }

    fn can_skip(&self, end: usize) -> bool {
        self.comments
            .get(self.next)
            .is_none_or(|comment| comment.range.start >= end)
    }

    fn enter(&mut self, node: Node) {
        while let Some(comment) = self.comments.get(self.next).copied() {
            if comment.range.end > node.start {
                break;
            }
            let around = Around {
                enclosing: self.parents.last().copied(),
                preceding: self.preceding,
                following: Some(node),
            };
            self.capture(comment, around);
        }
        self.preceding = None;
        self.parents.push(node);
        self.steps.push(Step::Leave(node));
        if !self.can_skip(node.end) {
            let children = self.children(node);
            for child in children.into_iter().rev() {
                self.steps.push(match child {
                    Child::One(node) => Step::Visit(node),
                    Child::Body(body) => Step::Body(body),
                });
            }
        }
    }

    fn body(&mut self, body: Vec<Node>) {
        match (body.first(), body.last()) {
            (Some(first), Some(last)) if body.len() > 1 && self.can_skip(last.end) => {
                self.steps.push(Step::Precede(*last));
                self.steps.push(Step::Visit(*first));
            }
            _ => self.steps.extend(body.into_iter().rev().map(Step::Visit)),
        }
    }

    fn leave(&mut self, node: Node) {
        self.parents.pop();
        while let Some(comment) = self.comments.get(self.next).copied() {
            if comment.range.start >= node.end && !self.trails(node, comment) {
                break;
            }
            let around = Around {
                enclosing: Some(node),
                preceding: self.preceding,
                following: None,
            };
            self.capture(comment, around);
        }
        self.preceding = Some(node);
    }

    fn trails(&self, node: Node, comment: Suppression) -> bool {
        let tokens = self.ast.tokens();
        let first = tokens.partition_point(|token| token.range.start < node.end);
        let is_trivia = tokens
            .iter()
            .skip(first)
            .take_while(|token| token.range.start < comment.range.start)
            .all(|token| {
                matches!(
                    token.kind,
                    TokenKind::Comment
                        | TokenKind::Newline
                        | TokenKind::NonLogicalNewline
                        | TokenKind::Indent
                        | TokenKind::Dedent
                )
            });
        if !is_trivia {
            return false;
        }
        indentation(self.ast.source(), comment.range.start).is_none()
            || self.least_indentation(node) < self.indentation_after(node, comment)
    }

    fn least_indentation(&self, node: Node) -> usize {
        let source = self.ast.source();
        let mut least = indentation(source, node.start).unwrap_or_default();
        if node.tag != Tag::Expression {
            return least;
        }
        let mut current = node.id;
        while self.holds_comment(self.ast.range(current)) {
            if let NodeKind::Expr(Expr::Call { func, .. }) = self.ast.kind(current)
                && let Some(open) = self.opening_after(self.ast.range(*func).end)
            {
                least = least.min(indentation(source, open).unwrap_or_default());
            }
            let ends_here = |child: &NodeId| self.ast.range(*child).end == node.end;
            let Some(child) = self.ast.children(current).filter(ends_here).last() else {
                break;
            };
            let start = self.ast.range(child).start;
            least = least.min(indentation(source, start).unwrap_or_default());
            current = child;
        }
        least
    }

    fn holds_comment(&self, range: TextRange) -> bool {
        let first = self
            .comments
            .partition_point(|comment| comment.range.start < range.start);
        self.comments
            .get(first)
            .is_some_and(|comment| comment.range.start < range.end)
    }

    fn opening_after(&self, offset: usize) -> Option<usize> {
        let tokens = self.ast.tokens();
        let first = tokens.partition_point(|token| token.range.start < offset);
        tokens
            .iter()
            .skip(first)
            .find(|token| token.kind == TokenKind::Lpar)
            .map(|token| token.range.start)
    }

    fn indentation_after(&self, preceding: Node, comment: Suppression) -> usize {
        let source = self.ast.source();
        let rest = source.get(preceding.end..).unwrap_or_default();
        let line_end = preceding.end + rest.find(['\n', '\r']).unwrap_or(rest.len());
        let tokens = self.ast.tokens();
        let first = tokens.partition_point(|token| token.range.start < line_end);
        tokens
            .iter()
            .skip(first)
            .take_while(|token| token.range.start < comment.range.end)
            .filter(|token| token.kind == TokenKind::Comment)
            .filter_map(|token| indentation(source, token.range.start))
            .min()
            .unwrap_or_default()
    }

    fn capture(&mut self, comment: Suppression, around: Around) {
        self.next += 1;
        if let Some(reason) = self.reason(comment, around) {
            self.ignored.push((comment.range, reason));
        }
    }

    fn reason(&self, comment: Suppression, around: Around) -> Option<&'static str> {
        let source = self.ast.source();
        let is_own_line = indentation(source, comment.range.start).is_some();
        if around
            .enclosing
            .is_some_and(|node| node.tag == Tag::Expression)
        {
            return Some(
                "it cannot be in an expression, pattern, argument list, or other non-statement",
            );
        }
        if comment.kind == Kind::Skip {
            return is_own_line.then_some("it cannot be on its own line");
        }
        if is_own_line && self.is_after_decorator(comment, around.enclosing) {
            return Some("it cannot be after a decorator");
        }
        if comment.kind == Kind::On {
            return (!is_own_line).then_some("it cannot be at the end of a line");
        }
        let (Some(enclosing), Some(preceding), Some(following)) =
            (around.enclosing, around.preceding, around.following)
        else {
            return None;
        };
        let is_above_block = is_own_line
            && self.is_first_alternate(enclosing, following)
            && self.indentation_after(preceding, comment)
                != indentation(source, preceding.start).unwrap_or_default();
        is_above_block.then_some("it cannot be directly above an alternate body")
    }

    fn is_after_decorator(&self, comment: Suppression, enclosing: Option<Node>) -> bool {
        let Some(statement) = enclosing
            .filter(|node| node.tag == Tag::Statement)
            .map(|node| node.id)
        else {
            return false;
        };
        let NodeKind::Stmt(
            Stmt::FunctionDef { name, .. }
            | Stmt::AsyncFunctionDef { name, .. }
            | Stmt::ClassDef { name, .. },
        ) = self.ast.kind(statement)
        else {
            return false;
        };
        comment.range.start < name.start
            && self
                .decorators(statement)
                .next()
                .is_some_and(|first| self.ast.range(first).end < comment.range.start)
    }

    fn is_first_alternate(&self, enclosing: Node, following: Node) -> bool {
        if enclosing.tag != Tag::Statement {
            return false;
        }
        let statement = enclosing.id;
        let starts = |field, tag| {
            self.field_of(statement, field)
                .next()
                .is_some_and(|first| following.is(tag, first))
        };
        let kind = self.ast.kind(statement);
        if matches!(
            kind,
            NodeKind::Stmt(Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. })
        ) {
            return starts(Field::Orelse, Tag::Statement);
        }
        if matches!(
            kind,
            NodeKind::Stmt(Stmt::Try { .. } | Stmt::TryStar { .. })
        ) {
            return starts(Field::Handlers, Tag::Handler)
                || starts(Field::Orelse, Tag::Statement)
                || starts(Field::Finalbody, Tag::Statement);
        }
        matches!(kind, NodeKind::Stmt(Stmt::If { .. }))
            && self
                .clauses(statement)
                .first()
                .is_some_and(|first| following.is(first.tag, first.id))
    }

    fn decorators(&self, statement: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        self.ast
            .children(statement)
            .filter(|child| self.ast.field(*child) == Some(Field::DecoratorList))
    }

    fn token_before(&self, offset: usize, text: &str) -> usize {
        let tokens = self.ast.tokens();
        let next = tokens.partition_point(|token| token.range.start < offset);
        tokens
            .get(..next)
            .unwrap_or_default()
            .iter()
            .rev()
            .find(|token| self.ast.text(token.range) == text)
            .map_or(offset, |token| token.range.start)
    }

    fn statement(&self, id: NodeId) -> Node {
        let range = self.ast.range(id);
        let start = self.decorators(id).next().map_or(range.start, |first| {
            self.token_before(self.ast.range(first).start, "@")
        });
        Node {
            start,
            end: range.end,
            tag: Tag::Statement,
            id,
        }
    }

    fn statements(&self, ids: impl Iterator<Item = NodeId>) -> Vec<Node> {
        ids.map(|id| self.statement(id)).collect()
    }

    fn field_of(&self, parent: NodeId, field: Field) -> impl Iterator<Item = NodeId> + '_ {
        self.ast
            .children(parent)
            .filter(move |child| self.ast.field(*child) == Some(field))
    }

    fn body_of(&self, parent: NodeId, field: Field) -> Child {
        Child::Body(self.statements(self.field_of(parent, field)))
    }

    fn leaf(&self, id: NodeId) -> Child {
        let range = self.ast.range(id);
        Child::One(Node {
            start: range.start,
            end: range.end,
            tag: Tag::Expression,
            id,
        })
    }

    fn clauses(&self, statement: NodeId) -> Vec<Node> {
        let mut found = Vec::new();
        let mut current = statement;
        loop {
            let orelse: Vec<NodeId> = self.field_of(current, Field::Orelse).collect();
            let (Some(first), Some(last)) = (orelse.first(), orelse.last()) else {
                return found;
            };
            let start = self.ast.range(*first).start;
            let is_elif = orelse.len() == 1
                && matches!(self.ast.kind(*first), NodeKind::Stmt(Stmt::If { .. }))
                && self
                    .ast
                    .source()
                    .get(start..)
                    .is_some_and(|rest| rest.starts_with("elif"));
            let end = self.ast.range(*last).end;
            if !is_elif {
                found.push(Node {
                    start: self.token_before(start, "else"),
                    end,
                    tag: Tag::Else,
                    id: current,
                });
                return found;
            }
            let body = self.field_of(*first, Field::Body).last();
            let end = body.map_or(end, |statement| self.ast.range(statement).end);
            found.push(Node {
                start,
                end,
                tag: Tag::Elif,
                id: *first,
            });
            current = *first;
        }
    }

    fn children(&self, node: Node) -> Vec<Child> {
        let id = node.id;
        match node.tag {
            Tag::Expression => Vec::new(),
            Tag::Decorator => vec![self.leaf(id)],
            Tag::Statement => self.statement_children(id),
            Tag::Elif => {
                let mut children: Vec<Child> = self
                    .field_of(id, Field::Test)
                    .map(|test| self.leaf(test))
                    .collect();
                children.push(self.body_of(id, Field::Body));
                children
            }
            Tag::Else => vec![self.body_of(id, Field::Orelse)],
            Tag::Handler | Tag::Case => self.compound_children(id),
        }
    }

    fn compound_children(&self, parent: NodeId) -> Vec<Child> {
        let mut children: Vec<Child> = self
            .ast
            .children(parent)
            .filter(|child| self.ast.field(*child) != Some(Field::Body))
            .map(|child| self.leaf(child))
            .collect();
        children.push(self.body_of(parent, Field::Body));
        children
    }

    fn statement_children(&self, statement: NodeId) -> Vec<Child> {
        let NodeKind::Stmt(kind) = self.ast.kind(statement) else {
            return self.leaves(statement);
        };
        if let Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. } = kind {
            return self.definition_children(statement, *name, true);
        }
        if let Stmt::ClassDef { name, .. } = kind {
            return self.definition_children(statement, *name, false);
        }
        if matches!(kind, Stmt::If { .. }) {
            let mut children = self.header_and_bodies(statement, &[Field::Body]);
            children.extend(self.clauses(statement).into_iter().map(Child::One));
            return children;
        }
        if matches!(
            kind,
            Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. }
        ) {
            return self.header_and_bodies(statement, &[Field::Body, Field::Orelse]);
        }
        if matches!(kind, Stmt::Try { .. } | Stmt::TryStar { .. }) {
            return self.try_children(statement);
        }
        if matches!(kind, Stmt::With { .. } | Stmt::AsyncWith { .. }) {
            let items = self.field_of(statement, Field::Items);
            let mut children: Vec<Child> = items.map(|item| self.item(item)).collect();
            children.push(self.body_of(statement, Field::Body));
            return children;
        }
        if let Stmt::Match { subject, .. } = kind {
            let mut children = vec![self.leaf(*subject)];
            let cases = self.field_of(statement, Field::Cases);
            children.extend(cases.map(|id| Child::One(self.case(id))));
            return children;
        }
        self.leaves(statement)
    }

    fn leaves(&self, parent: NodeId) -> Vec<Child> {
        self.ast
            .children(parent)
            .map(|child| self.leaf(child))
            .collect()
    }

    fn try_children(&self, statement: NodeId) -> Vec<Child> {
        let mut children = vec![self.body_of(statement, Field::Body)];
        let handlers = self.field_of(statement, Field::Handlers);
        children.extend(handlers.map(|id| Child::One(self.clause(id, Tag::Handler))));
        children.push(self.body_of(statement, Field::Orelse));
        children.push(self.body_of(statement, Field::Finalbody));
        children
    }

    fn header_and_bodies(&self, statement: NodeId, bodies: &[Field]) -> Vec<Child> {
        let is_header =
            |child: &NodeId| !matches!(self.ast.field(*child), Some(Field::Body | Field::Orelse));
        let mut children: Vec<Child> = self
            .ast
            .children(statement)
            .filter(is_header)
            .map(|child| self.leaf(child))
            .collect();
        children.extend(bodies.iter().map(|field| self.body_of(statement, *field)));
        children
    }

    fn definition_children(
        &self,
        statement: NodeId,
        name: TextRange,
        is_function: bool,
    ) -> Vec<Child> {
        let mut children: Vec<Child> = self
            .decorators(statement)
            .map(|expression| {
                let range = self.ast.range(expression);
                Child::One(Node {
                    start: self.token_before(range.start, "@"),
                    end: range.end,
                    tag: Tag::Decorator,
                    id: expression,
                })
            })
            .collect();
        let mut after = name.end;
        if let Some(parameters) = self.bracketed(after, "[") {
            after = parameters.end;
            children.push(Child::One(parameters));
        }
        children.extend(self.bracketed(after, "(").map(Child::One));
        if is_function {
            let returns = self.field_of(statement, Field::Returns);
            children.extend(returns.map(|id| self.leaf(id)));
        }
        children.push(self.body_of(statement, Field::Body));
        children
    }

    fn bracketed(&self, offset: usize, opening: &str) -> Option<Node> {
        let tokens = self.ast.tokens();
        let first = tokens.partition_point(|token| token.range.start < offset);
        let mut significant = tokens.iter().skip(first).filter(|token| {
            !matches!(
                token.kind,
                TokenKind::Comment | TokenKind::NonLogicalNewline
            )
        });
        let open = significant.next()?;
        if self.ast.text(open.range) != opening {
            return None;
        }
        let mut depth = 1_usize;
        let close = significant.find(|token: &&Token| {
            match self.ast.text(token.range) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                _ => {}
            }
            depth == 0
        })?;
        Some(Node {
            start: open.range.start,
            end: close.range.end,
            tag: Tag::Expression,
            id: self.ast.root(),
        })
    }

    fn clause(&self, id: NodeId, tag: Tag) -> Node {
        let range = self.ast.range(id);
        Node {
            start: range.start,
            end: range.end,
            tag,
            id,
        }
    }

    fn case(&self, id: NodeId) -> Node {
        let mut node = self.clause(id, Tag::Case);
        if let Some(pattern) = self.ast.children(id).next() {
            node.start = self.token_before(self.ast.range(pattern).start, "case");
        }
        if let Some(last) = self.ast.children(id).last() {
            node.end = self.ast.range(last).end;
        }
        node
    }

    fn item(&self, id: NodeId) -> Child {
        let children: Vec<NodeId> = self.ast.children(id).collect();
        let start = children.first().map(|child| self.ast.range(*child).start);
        let end = children.last().map(|child| self.ast.range(*child).end);
        let range = self.ast.range(id);
        Child::One(Node {
            start: start.unwrap_or(range.start),
            end: end.unwrap_or(range.end),
            tag: Tag::Expression,
            id,
        })
    }
}
