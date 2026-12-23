use seedbed_python::{ExceptHandler, Mod, NodeId, NodeKind, NodeList, Stmt, Tree};

use crate::index::position;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockName {
    Body,
    Orelse,
    Finalbody,
    Handler,
    Case,
}

impl BlockName {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            BlockName::Body => "body",
            BlockName::Orelse => "orelse",
            BlockName::Finalbody => "finalbody",
            BlockName::Handler => "handler",
            BlockName::Case => "case",
        }
    }
}

#[derive(Clone, Copy)]
pub struct Block<'ast> {
    pub owner: NodeId,
    pub name: BlockName,
    pub statements: &'ast [NodeId],
}

struct Blocks<'ast> {
    tree: &'ast Tree,
    found: Vec<Block<'ast>>,
}

pub(crate) fn blocks(tree: &Tree, id: NodeId) -> Vec<Block<'_>> {
    let mut blocks = Blocks {
        tree,
        found: Vec::new(),
    };
    match blocks.kind(id) {
        NodeKind::Mod(Mod::Module { body, .. } | Mod::Interactive { body }) => {
            blocks.add(id, BlockName::Body, *body);
        }
        NodeKind::Stmt(statement) => blocks.statement(id, statement),
        NodeKind::Mod(Mod::Expression { .. } | Mod::FunctionType { .. })
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => {}
    }
    blocks.found
}

impl<'ast> Blocks<'ast> {
    fn kind(&self, id: NodeId) -> &'ast NodeKind {
        &self.tree.nodes[position(id.0)].kind
    }

    fn list(&self, list: NodeList) -> &'ast [NodeId] {
        let start = position(list.start);
        &self.tree.lists[start..start + position(list.len)]
    }

    fn add(&mut self, owner: NodeId, name: BlockName, list: NodeList) {
        let statements = self.list(list);
        if !statements.is_empty() {
            self.found.push(Block {
                owner,
                name,
                statements,
            });
        }
    }

    fn statement(&mut self, id: NodeId, statement: &Stmt) {
        match statement {
            Stmt::FunctionDef { body, .. }
            | Stmt::AsyncFunctionDef { body, .. }
            | Stmt::ClassDef { body, .. }
            | Stmt::With { body, .. }
            | Stmt::AsyncWith { body, .. } => self.add(id, BlockName::Body, *body),
            Stmt::For { body, orelse, .. }
            | Stmt::AsyncFor { body, orelse, .. }
            | Stmt::While { body, orelse, .. }
            | Stmt::If { body, orelse, .. } => {
                self.add(id, BlockName::Body, *body);
                self.add(id, BlockName::Orelse, *orelse);
            }
            Stmt::Try {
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
            } => {
                self.add(id, BlockName::Body, *body);
                self.handlers(*handlers);
                self.add(id, BlockName::Orelse, *orelse);
                self.add(id, BlockName::Finalbody, *finalbody);
            }
            Stmt::Match { cases, .. } => self.cases(*cases),
            Stmt::Return { .. }
            | Stmt::Delete { .. }
            | Stmt::Assign { .. }
            | Stmt::TypeAlias { .. }
            | Stmt::AugAssign { .. }
            | Stmt::AnnAssign { .. }
            | Stmt::Raise { .. }
            | Stmt::Assert { .. }
            | Stmt::Import { .. }
            | Stmt::ImportFrom { .. }
            | Stmt::Global { .. }
            | Stmt::Nonlocal { .. }
            | Stmt::Expr { .. }
            | Stmt::Pass
            | Stmt::Break
            | Stmt::Continue => {}
        }
    }

    fn handlers(&mut self, handlers: NodeList) {
        for id in self.list(handlers) {
            if let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { body, .. }) =
                self.kind(*id)
            {
                self.add(*id, BlockName::Handler, *body);
            }
        }
    }

    fn cases(&mut self, cases: NodeList) {
        for id in self.list(cases) {
            if let NodeKind::MatchCase(case) = self.kind(*id) {
                self.add(*id, BlockName::Case, case.body);
            }
        }
    }
}
