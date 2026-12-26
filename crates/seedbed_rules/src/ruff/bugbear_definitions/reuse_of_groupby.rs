use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REUSE_OF_GROUPBY_GENERATOR: Rule = Rule {
    name: "reuse-of-groupby-generator",
    summary: "a groupby() group used more than once",
    advice: "turn the group into a list first",
    origin: Origin::Ruff("B031"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
enum Step {
    Visit(NodeId),
    Children(NodeId),
    Comprehension(NodeId),
    Nested(bool),
    Branches,
    Branch,
    Join,
    Reset,
}

struct Finder<'ast> {
    ast: &'ast Ast,
    group: std::borrow::Cow<'ast, str>,
    uses: u32,
    nested: bool,
    overridden: bool,
    branches: Vec<Vec<u32>>,
    steps: Vec<Step>,
    reused: Vec<NodeId>,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kinds(&[NodeType::For, NodeType::AsyncFor]) {
        let Some((group, body)) = grouped(file, statement) else {
            continue;
        };
        report(file, reused(ast, group, body), found);
    }
}

fn report(file: &FileContext<'_>, reused: Vec<NodeId>, found: &mut Diagnostics) {
    for node in reused {
        let message = "the generator from `itertools.groupby()` is used more than once";
        found.push(file, node, message.to_owned());
    }
}

fn reused(ast: &Ast, group: seedbed_python::TextRange, body: &[NodeId]) -> Vec<NodeId> {
    let mut finder = Finder {
        ast,
        group: ast.identifier(group),
        uses: 0,
        nested: false,
        overridden: false,
        branches: Vec::new(),
        steps: Vec::new(),
        reused: Vec::new(),
    };
    finder.then(body.iter().copied().map(Step::Visit));
    finder.run();
    finder.reused
}

fn grouped<'ast>(
    file: &FileContext<'ast>,
    statement: NodeId,
) -> Option<(seedbed_python::TextRange, &'ast [NodeId])> {
    let ast = file.ast;
    let NodeKind::Stmt(
        Stmt::For {
            target, iter, body, ..
        }
        | Stmt::AsyncFor {
            target, iter, body, ..
        },
    ) = ast.kind(statement)
    else {
        return None;
    };
    let call = call_arguments::call(ast, *iter)?;
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(*target) else {
        return None;
    };
    let [_, group] = ast.list(*elts) else {
        return None;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*group) else {
        return None;
    };
    let is_groupby = seen_name::qualified_name(file, Place::file(call.func))
        .is_some_and(|name| name.is("itertools.groupby"));
    is_groupby.then(|| (*id, ast.list(*body)))
}

impl Finder<'_> {
    fn then(&mut self, steps: impl IntoIterator<Item = Step>) {
        let at = self.steps.len();
        self.steps.extend(steps);
        self.steps[at..].reverse();
    }

    fn run(&mut self) {
        while let Some(step) = self.steps.pop() {
            match step {
                Step::Visit(node) => self.visit(node),
                Step::Children(node) => self.children(node),
                Step::Comprehension(node) => self.comprehension(node),
                Step::Nested(nested) => self.nested = nested,
                Step::Branches => self.branches.push(Vec::new()),
                Step::Branch => self.open_branch(),
                Step::Join => {
                    let most = self.branches.pop().unwrap_or_default();
                    self.count(most.into_iter().max().unwrap_or(0));
                }
                Step::Reset => self.reset(),
            }
        }
    }

    fn open_branch(&mut self) {
        if let Some(last) = self.branches.last_mut() {
            last.push(0);
        }
    }

    fn count(&mut self, uses: u32) {
        match self.branches.last_mut().and_then(|last| last.last_mut()) {
            Some(last) => *last += uses,
            None => self.uses += uses,
        }
    }

    fn reset(&mut self) {
        match self.branches.last_mut().and_then(|last| last.last_mut()) {
            Some(last) => *last = 0,
            None => self.uses = 0,
        }
    }

    fn is_group(&self, node: NodeId) -> bool {
        matches!(
            self.ast.kind(node),
            NodeKind::Expr(Expr::Name { id, .. }) if self.ast.identifier(*id) == self.group
        )
    }

    fn visit(&mut self, node: NodeId) {
        match self.ast.kind(node) {
            NodeKind::Stmt(statement) => self.statement(node, statement),
            NodeKind::Expr(expression) => self.expression(node, expression),
            NodeKind::Mod(_)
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
            | NodeKind::TypeParam(_) => {
                if !self.overridden {
                    self.children(node);
                }
            }
        }
    }

    fn statement(&mut self, node: NodeId, statement: &Stmt) {
        if self.overridden {
            return;
        }
        let ast = self.ast;
        match statement {
            Stmt::For {
                target, iter, body, ..
            }
            | Stmt::AsyncFor {
                target, iter, body, ..
            } => self.for_loop((*target, *iter), ast.list(*body)),
            Stmt::While { body, .. } => self.loop_body(ast.list(*body)),
            Stmt::If { .. } => self.if_chain(node),
            Stmt::Match { subject, cases } => self.match_cases(*subject, ast.list(*cases)),
            Stmt::Assign { targets, value, .. } => {
                let overrides = ast
                    .list(*targets)
                    .iter()
                    .any(|target| self.is_group(*target));
                self.assign(overrides, Some(*value));
            }
            Stmt::AnnAssign { target, value, .. } => self.assign(self.is_group(*target), *value),
            Stmt::Continue | Stmt::Break => self.reset(),
            Stmt::Return { value } => {
                self.then(value.map(Step::Visit).into_iter().chain([Step::Reset]));
            }
            Stmt::FunctionDef { .. }
            | Stmt::AsyncFunctionDef { .. }
            | Stmt::ClassDef { .. }
            | Stmt::Delete { .. }
            | Stmt::TypeAlias { .. }
            | Stmt::AugAssign { .. }
            | Stmt::With { .. }
            | Stmt::AsyncWith { .. }
            | Stmt::Raise { .. }
            | Stmt::Try { .. }
            | Stmt::TryStar { .. }
            | Stmt::Assert { .. }
            | Stmt::Import { .. }
            | Stmt::ImportFrom { .. }
            | Stmt::Global { .. }
            | Stmt::Nonlocal { .. }
            | Stmt::Expr { .. }
            | Stmt::Pass => self.children(node),
        }
    }

    fn match_cases(&mut self, subject: NodeId, cases: &[NodeId]) {
        let branches = cases
            .iter()
            .flat_map(|case| [Step::Branch, Step::Visit(*case)]);
        let steps = [Step::Visit(subject), Step::Branches];
        self.then(steps.into_iter().chain(branches).chain([Step::Join]));
    }

    fn assign(&mut self, overrides: bool, value: Option<NodeId>) {
        if overrides {
            self.overridden = true;
        } else {
            self.then(value.map(Step::Visit));
        }
    }

    fn for_loop(&mut self, (target, iter): (NodeId, NodeId), body: &[NodeId]) {
        if self.is_group(target) {
            self.overridden = true;
            return;
        }
        if self.is_group(iter) {
            self.count(1);
            if self.uses > 1 {
                self.reused.push(iter);
            }
        }
        self.loop_body(body);
    }

    fn loop_body(&mut self, body: &[NodeId]) {
        let visits = body.iter().copied().map(Step::Visit);
        let steps = [Step::Nested(true)].into_iter().chain(visits);
        self.then(steps.chain([Step::Nested(false)]));
    }

    fn if_chain(&mut self, node: NodeId) {
        let ast = self.ast;
        let mut steps = Vec::new();
        let mut clause = node;
        let mut is_first = true;
        while let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(clause) {
            if is_first {
                steps.extend([Step::Visit(*test), Step::Branches, Step::Branch]);
            } else {
                steps.extend([Step::Branch, Step::Visit(*test)]);
            }
            steps.extend(ast.list(*body).iter().copied().map(Step::Visit));
            is_first = false;
            let orelse = ast.list(*orelse);
            if let Some(elif) = elif_clause(ast, orelse) {
                clause = elif;
                continue;
            }
            if !orelse.is_empty() {
                steps.push(Step::Branch);
                steps.extend(orelse.iter().copied().map(Step::Visit));
            }
            break;
        }
        steps.push(Step::Join);
        self.then(steps);
    }

    fn expression(&mut self, node: NodeId, expression: &Expr) {
        if let Expr::NamedExpr { target, .. } = expression
            && self.is_group(*target)
        {
            self.overridden = true;
        }
        if self.overridden {
            return;
        }
        if matches!(
            expression,
            Expr::ListComp { .. } | Expr::SetComp { .. } | Expr::DictComp { .. }
        ) {
            self.collection(node);
        } else if self.is_group(node) {
            self.used(node);
        } else {
            self.children(node);
        }
    }

    fn used(&mut self, node: NodeId) {
        self.count(1);
        let in_branches: u32 = self
            .branches
            .iter()
            .map(|branch| branch.last().copied().unwrap_or(0))
            .sum();
        if self.nested || self.uses + in_branches > 1 {
            self.reused.push(node);
        }
    }

    fn collection(&mut self, node: NodeId) {
        let ast = self.ast;
        let is_generator = |child: &NodeId| ast.field(*child) == Some(Field::Generators);
        let generators = ast.children(node).filter(is_generator);
        let mut steps: Vec<Step> = generators.map(Step::Comprehension).collect();
        let elements = ast.children(node).filter(|child| !is_generator(child));
        steps.push(Step::Nested(true));
        steps.extend(elements.map(Step::Children));
        steps.push(Step::Nested(false));
        self.then(steps);
    }

    fn comprehension(&mut self, node: NodeId) {
        let NodeKind::Comprehension(comprehension) = self.ast.kind(node) else {
            return;
        };
        if self.is_group(comprehension.target) {
            self.overridden = true;
        }
        if self.overridden {
            return;
        }
        if self.is_group(comprehension.iter) {
            self.count(1);
            if self.uses > 1 {
                self.reused.push(comprehension.iter);
            }
        }
    }

    fn children(&mut self, node: NodeId) {
        let ast = self.ast;
        let mut children: Vec<NodeId> = ast.children(node).collect();
        children.sort_by_key(|child| rank(ast, node, *child));
        if let NodeKind::Expr(Expr::Dict { keys, values }) = ast.kind(node) {
            let pairs = ast.optional_list(*keys).iter().zip(ast.list(*values));
            children = pairs
                .flat_map(|(key, value)| key.iter().copied().chain([*value]))
                .collect();
        }
        let is_generator = matches!(ast.kind(node), NodeKind::Expr(Expr::GeneratorExp { .. }));
        self.then(children.into_iter().map(|child| {
            if is_generator && ast.field(child) == Some(Field::Generators) {
                Step::Comprehension(child)
            } else {
                Step::Visit(child)
            }
        }));
    }
}

fn elif_clause(ast: &Ast, orelse: &[NodeId]) -> Option<NodeId> {
    let [only] = orelse else {
        return None;
    };
    ast.text(ast.range(*only))
        .starts_with("elif")
        .then_some(*only)
}

fn rank(ast: &Ast, parent: NodeId, child: NodeId) -> u8 {
    let Some(field) = ast.field(child) else {
        return 0;
    };
    match (ast.kind(parent), field) {
        (
            NodeKind::Stmt(Stmt::AugAssign { .. }) | NodeKind::Expr(Expr::NamedExpr { .. }),
            Field::Target,
        )
        | (NodeKind::Expr(Expr::GeneratorExp { .. }), Field::Elt) => 1,
        (_, Field::DecoratorList) => 0,
        (_, Field::TypeParams) => 1,
        (NodeKind::Arguments(_), Field::Defaults) => 0,
        (NodeKind::Arguments(_), Field::KwDefaults) => 1,
        (NodeKind::Arguments(_), _) => 2,
        (NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. }), Field::Args) => {
            2
        }
        (NodeKind::Stmt(Stmt::ClassDef { .. }), Field::Bases) => 2,
        (NodeKind::Stmt(Stmt::ClassDef { .. }), Field::Keywords)
        | (
            NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. }),
            Field::Returns,
        ) => 3,
        (
            NodeKind::Stmt(
                Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. },
            ),
            Field::Body,
        ) => 4,
        _ => 0,
    }
}
