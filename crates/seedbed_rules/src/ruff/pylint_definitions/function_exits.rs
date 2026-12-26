use std::collections::HashMap;

use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, NodeList, Pattern, Stmt};
use seedbed_python_ast::Constant;

use super::names_builtin;
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum End {
    Nothing,
    Implicit,
    Raise,
    RaiseNotImplemented,
    Return,
    RaiseOrReturn,
    ConditionalReturn,
}

impl End {
    pub(super) fn always_raises(self) -> bool {
        matches!(self, End::Raise | End::RaiseNotImplemented)
    }

    pub(super) fn is_implicit(self) -> bool {
        self == End::Implicit
    }

    fn has_return(self) -> bool {
        matches!(
            self,
            End::Return | End::RaiseOrReturn | End::ConditionalReturn
        )
    }

    fn then(self, after: End) -> End {
        if self == End::Nothing {
            after
        } else if after == End::Nothing {
            self
        } else if self == End::Implicit {
            after
        } else if after == End::Implicit {
            self
        } else {
            self.both(after)
        }
    }

    fn or(self, other: End) -> End {
        if self == End::Nothing {
            return other;
        }
        if other == End::Nothing {
            return self;
        }
        if self != End::Implicit && other != End::Implicit {
            return self.both(other);
        }
        let paired = if self == End::Implicit { other } else { self };
        if paired == End::Implicit || paired.always_raises() {
            End::Implicit
        } else {
            End::ConditionalReturn
        }
    }

    fn both(self, other: End) -> End {
        if self == other {
            self
        } else if self.always_raises() && other.always_raises() {
            End::Raise
        } else if matches!(
            (self, other),
            (End::Return, End::ConditionalReturn) | (End::ConditionalReturn, End::Return)
        ) {
            End::Return
        } else {
            End::RaiseOrReturn
        }
    }
}

#[derive(Clone, Copy)]
struct Summary {
    end: End,
    breaks: bool,
}

const EMPTY: Summary = Summary {
    end: End::Implicit,
    breaks: false,
};

pub(super) struct Exits {
    pub(super) end: End,
    pub(super) returns: Vec<NodeId>,
}

pub(super) fn is_stub(file: &FileContext<'_>, body: NodeList) -> bool {
    file.ast.list(body).iter().all(|statement| {
        let kind = file.ast.kind(*statement);
        if let NodeKind::Stmt(Stmt::Expr { value }) = kind {
            return matches!(
                file.ast.constant(*value),
                Some(Constant::Text(_) | Constant::Ellipsis)
            );
        }
        if let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = kind {
            let named = callable(file, *exc);
            return ["NotImplementedError", "NotImplemented"]
                .iter()
                .any(|name| names_builtin(file, named, name));
        }
        matches!(kind, NodeKind::Stmt(Stmt::Pass))
    })
}

fn callable(file: &FileContext<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(node) {
        return *func;
    }
    node
}

struct Reader<'file, 'run> {
    file: &'file FileContext<'run>,
    blocks: HashMap<u32, Summary>,
}

pub(super) fn of(file: &FileContext<'_>, body: NodeList) -> Exits {
    let body = file.ast.list(body);
    let mut found = vec![body];
    let mut returns = Vec::new();
    let mut next = 0;
    while let Some(statements) = found.get(next).copied() {
        next += 1;
        for statement in statements {
            gather(file, *statement, &mut found, &mut returns);
        }
    }
    let mut reader = Reader {
        file,
        blocks: HashMap::new(),
    };
    for statements in found.iter().rev() {
        if let Some(first) = statements.first() {
            let summary = reader.summary(statements);
            reader.blocks.insert(first.0, summary);
        }
    }
    Exits {
        end: reader.block(body).end,
        returns,
    }
}

fn gather<'ast>(
    file: &FileContext<'ast>,
    statement: NodeId,
    found: &mut Vec<&'ast [NodeId]>,
    returns: &mut Vec<NodeId>,
) {
    let ast = file.ast;
    let kind = ast.kind(statement);
    if matches!(
        kind,
        NodeKind::Stmt(
            Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. }
        )
    ) {
        return;
    }
    if matches!(kind, NodeKind::Stmt(Stmt::Return { .. })) {
        returns.push(statement);
    } else if matches!(kind, NodeKind::Stmt(Stmt::If { .. })) {
        let (clauses, _) = if_clauses(file, statement);
        found.extend(clauses.into_iter().map(|clause| ast.list(clause)));
    } else {
        found.extend(ast.blocks(statement).iter().map(|block| block.statements));
    }
}

fn if_clauses(file: &FileContext<'_>, statement: NodeId) -> (Vec<NodeList>, bool) {
    let mut clauses = Vec::new();
    let mut next = statement;
    while let NodeKind::Stmt(Stmt::If { body, orelse, .. }) = file.ast.kind(next) {
        clauses.push(*body);
        match file.ast.list(*orelse).first() {
            Some(first) if is_elif(file, *first) => next = *first,
            Some(_) => {
                clauses.push(*orelse);
                return (clauses, true);
            }
            None => break,
        }
    }
    (clauses, false)
}

fn is_elif(file: &FileContext<'_>, node: NodeId) -> bool {
    let start = file.ast.range(node).start;
    file.ast
        .source()
        .get(start..)
        .is_some_and(|rest| rest.starts_with("elif"))
}

impl Reader<'_, '_> {
    fn block(&self, statements: &[NodeId]) -> Summary {
        statements
            .first()
            .and_then(|first| self.blocks.get(&first.0))
            .copied()
            .unwrap_or(EMPTY)
    }

    fn list(&self, list: NodeList) -> Summary {
        self.block(self.file.ast.list(list))
    }

    fn summary(&self, statements: &[NodeId]) -> Summary {
        let mut end = End::Nothing;
        let mut breaks = None;
        for statement in statements {
            let NodeKind::Stmt(kind) = self.file.ast.kind(*statement) else {
                continue;
            };
            let (next, decided) = self.statement(end, *statement, kind);
            end = next;
            breaks = breaks.or(decided);
        }
        Summary {
            end: if end == End::Nothing {
                End::Implicit
            } else {
                end
            },
            breaks: breaks.unwrap_or(false),
        }
    }

    fn statement(&self, end: End, id: NodeId, statement: &Stmt) -> (End, Option<bool>) {
        if let Stmt::For { body, orelse, .. }
        | Stmt::AsyncFor { body, orelse, .. }
        | Stmt::While { body, orelse, .. } = statement
        {
            return self.loop_statement(end, *body, *orelse);
        }
        if let Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        }
        | Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        } = statement
        {
            return self.try_statement(end, *handlers, [*body, *orelse, *finalbody]);
        }
        if let Stmt::With { body, .. } | Stmt::AsyncWith { body, .. } = statement {
            let body = self.list(*body);
            return (end.then(body.end), body.breaks.then_some(true));
        }
        if let Stmt::Match { cases, .. } = statement {
            return self.match_statement(end, *cases);
        }
        if let Stmt::Raise { exc, .. } = statement {
            return (end.then(self.raised(*exc)), Some(false));
        }
        if matches!(statement, Stmt::If { .. }) {
            return self.if_statement(end, id);
        }
        if matches!(statement, Stmt::Return { .. }) {
            return (end.then(End::RaiseOrReturn), Some(false));
        }
        (end, matches!(statement, Stmt::Break).then_some(true))
    }

    fn raised(&self, exception: Option<NodeId>) -> End {
        let is_not_implemented = exception.is_some_and(|exception| {
            let named = callable(self.file, exception);
            names_builtin(self.file, named, "NotImplementedError")
        });
        if is_not_implemented {
            End::RaiseNotImplemented
        } else {
            End::Raise
        }
    }

    fn loop_statement(&self, end: End, body: NodeList, orelse: NodeList) -> (End, Option<bool>) {
        let inner = self.list(body);
        let other = self.list(orelse);
        let decided = if inner.end.has_return() {
            Some(false)
        } else {
            other.breaks.then_some(true)
        };
        if self.always_breaks(body) {
            return (end, decided);
        }
        let end = end.then(inner.end);
        if inner.breaks {
            (end, decided)
        } else {
            (end.then(other.end), decided)
        }
    }

    fn always_breaks(&self, body: NodeList) -> bool {
        self.file
            .ast
            .list(body)
            .iter()
            .find_map(|statement| {
                let kind = self.file.ast.kind(*statement);
                let breaks = matches!(kind, NodeKind::Stmt(Stmt::Break));
                let leaves = matches!(
                    kind,
                    NodeKind::Stmt(Stmt::Return { .. } | Stmt::Raise { .. })
                );
                (breaks || leaves).then_some(breaks)
            })
            .unwrap_or(false)
    }

    fn if_statement(&self, end: End, id: NodeId) -> (End, Option<bool>) {
        let (clauses, is_exhaustive) = if_clauses(self.file, id);
        let mut branches = End::Nothing;
        let mut breaks = false;
        for clause in clauses {
            let clause = self.list(clause);
            branches = branches.or(clause.end);
            breaks |= clause.breaks;
        }
        let end = if is_exhaustive {
            end.then(branches)
        } else if branches.has_return() {
            end.then(End::ConditionalReturn)
        } else {
            end
        };
        (end, breaks.then_some(true))
    }

    fn match_statement(&self, end: End, cases: NodeList) -> (End, Option<bool>) {
        let mut branches = End::Nothing;
        let mut breaks = false;
        let mut is_exhaustive = false;
        for case in self.file.ast.list(cases) {
            let NodeKind::MatchCase(case) = self.file.ast.kind(*case) else {
                continue;
            };
            let body = self.list(case.body);
            branches = branches.or(body.end);
            breaks |= body.breaks;
            is_exhaustive |= case.guard.is_none() && self.is_wildcard(case.pattern);
        }
        let branches = end.then(branches);
        let end = if is_exhaustive {
            end.then(branches)
        } else if branches.has_return() {
            end.then(End::ConditionalReturn)
        } else {
            end
        };
        (end, breaks.then_some(true))
    }

    fn is_wildcard(&self, pattern: NodeId) -> bool {
        let mut waiting = vec![pattern];
        while let Some(node) = waiting.pop() {
            let kind = self.file.ast.kind(node);
            if let NodeKind::Pattern(Pattern::MatchOr { patterns }) = kind {
                waiting.extend(self.file.ast.list(*patterns));
            } else if !matches!(
                kind,
                NodeKind::Pattern(Pattern::MatchAs { pattern: None, .. })
            ) {
                return false;
            }
        }
        true
    }

    fn try_statement(
        &self,
        end: End,
        handlers: NodeList,
        [body, orelse, finalbody]: [NodeList; 3],
    ) -> (End, Option<bool>) {
        let body = self.list(body);
        let finally = self.list(finalbody);
        let mut end = end;
        if body.end.has_return() {
            end = end.then(End::ConditionalReturn);
        }
        end = end.then(finally.end);
        let mut branches = End::Nothing;
        let mut breaks = body.breaks || finally.breaks || self.list(orelse).breaks;
        for handler in self.file.ast.list(handlers) {
            if let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { body, .. }) =
                self.file.ast.kind(*handler)
            {
                let handler = self.list(*body);
                branches = branches.or(handler.end);
                breaks |= handler.breaks;
            }
        }
        if !self.file.ast.list(orelse).is_empty() {
            end = end.then(branches.or(self.list(orelse).end));
        } else if branches.has_return() {
            end = end.then(End::ConditionalReturn);
        }
        (end, breaks.then_some(true))
    }
}
