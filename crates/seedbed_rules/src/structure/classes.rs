use std::collections::HashMap;

use seedbed_project::{Base, Definition, DefinitionId, DefinitionKind, FileId, ProjectIndex};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};
use seedbed_python_semantic::Place;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};
use crate::structure::bases::{BaseKind, Kind, listed, makes_a_record};

const DESCRIPTORS: [&str; 3] = [
    "builtins.classmethod",
    "builtins.property",
    "builtins.staticmethod",
];
const NOT_IMPLEMENTED: &str = "builtins.NotImplementedError";
const META: &str = ".Meta";

pub(crate) const CLASSES: Rule = Rule {
    name: "classes",
    summary: "a class without exactly one kind, or a data class that holds behavior",
    advice: "keep data in records and behavior in module functions, except for framework subclasses and exceptions",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

#[derive(Clone, Copy)]
enum Progress {
    Open,
    Settled(Option<Kind>),
}

struct Kinds<'index> {
    index: &'index ProjectIndex,
    listed: HashMap<&'static str, BaseKind>,
    progress: HashMap<DefinitionId, Progress>,
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let kinds = Kinds::new(project.index);
    let mut classes: HashMap<(FileId, u32), Option<Kind>> = HashMap::new();
    for (id, class) in project.index.definitions() {
        if class.kind != DefinitionKind::Class {
            continue;
        }
        let file = &project.files[class.file.at()];
        let owner = file.ast.parent(class.node);
        let owner = owner.and_then(|owner| classes.get(&(class.file, owner.0)));
        let owner = owner.copied();
        let kind = if owner == Some(Some(Kind::Model)) && kinds.is_meta(class) {
            Some(Kind::Meta)
        } else {
            kinds.settled(id)
        };
        classes.insert((class.file, class.node.0), kind);
        if kind.is_none() && owner == Some(None) && class.name.ends_with(META) {
            continue;
        }
        check_class(file, class.node, kind, found);
    }
}

fn check_class(
    file: &FileContext<'_>,
    class: NodeId,
    kind: Option<Kind>,
    found: &mut ProjectDiagnostics,
) {
    let NodeKind::Stmt(Stmt::ClassDef { name, body, .. }) = file.ast.kind(class) else {
        return;
    };
    let name = file.ast.identifier(*name);
    let subject = file.ast.dotted_name(class).unwrap_or_default();
    let Some(kind) = kind else {
        let message =
            format!("class {name} is not a dataclass, exception, shape or framework subclass");
        found.push_named(file, class, &subject, message);
        return;
    };
    if may_behave(kind) {
        return;
    }
    for statement in file.ast.list(*body) {
        if !is_declaration(file, *statement, kind) {
            let message = format!("class {name} declares behavior, move it to a module function");
            found.push_named(file, *statement, &subject, message);
        }
    }
}

fn may_behave(kind: Kind) -> bool {
    match kind {
        Kind::Model | Kind::Framework | Kind::Exception => true,
        Kind::Record | Kind::Choices | Kind::Protocol | Kind::Meta => false,
    }
}

impl<'index> Kinds<'index> {
    fn new(index: &'index ProjectIndex) -> Self {
        let mut kinds = Self {
            index,
            listed: listed(),
            progress: HashMap::new(),
        };
        for (id, definition) in index.definitions() {
            if definition.kind == DefinitionKind::Class {
                kinds.settle(id);
            }
        }
        kinds
    }

    fn settled(&self, class: DefinitionId) -> Option<Kind> {
        match self.progress.get(&class) {
            Some(Progress::Settled(kind)) => *kind,
            Some(Progress::Open) | None => None,
        }
    }

    fn settle(&mut self, class: DefinitionId) {
        let mut waiting = vec![class];
        while let Some(next) = waiting.last().copied() {
            if matches!(self.progress.get(&next), Some(Progress::Settled(_))) {
                waiting.pop();
                continue;
            }
            self.progress.insert(next, Progress::Open);
            let known = waiting.len();
            let bases = &self.index.definition(next).bases;
            for name in bases.iter().flat_map(|base| &base.names) {
                let classes = self.classes_named(name, Some(next));
                waiting.extend(classes.filter(|one| !self.progress.contains_key(one)));
            }
            if waiting.len() == known {
                let kind = self.kind_of(next);
                self.progress.insert(next, Progress::Settled(kind));
            }
        }
    }

    fn classes_named(
        &self,
        name: &str,
        heir: Option<DefinitionId>,
    ) -> impl Iterator<Item = DefinitionId> {
        let index = self.index;
        index
            .definitions_of(name)
            .filter(|(_, one)| one.kind == DefinitionKind::Class)
            .map(|(id, _)| id)
            .filter(move |id| heir.is_none_or(|heir| may_inherit(index, heir, *id)))
    }

    fn kind_of(&self, id: DefinitionId) -> Option<Kind> {
        let class = self.index.definition(id);
        let decorators = class.decorators.iter().flat_map(|one| &one.names);
        let mut found = decorators
            .filter(|name| makes_a_record(name))
            .map(|_| Kind::Record)
            .next();
        for base in &class.bases {
            let BaseKind::Only(kind) = self.kind_named(&base.names, Some(id))? else {
                continue;
            };
            if found.is_some_and(|found| found != kind) {
                return None;
            }
            found = Some(kind);
        }
        found
    }

    fn kind_named(&self, names: &[String], heir: Option<DefinitionId>) -> Option<BaseKind> {
        let is_known = |name: &&String| {
            self.listed.contains_key(name.as_str())
                || self.index.definitions_of(name).next().is_some()
        };
        let has_known = names.iter().any(|name| is_known(&name));
        let mut meanings = names
            .iter()
            .filter(|name| !has_known || is_known(name))
            .flat_map(|name| self.meanings(name, heir));
        let first = meanings.next()??;
        meanings.all(|kind| kind == Some(first)).then_some(first)
    }

    fn meanings(&self, name: &str, heir: Option<DefinitionId>) -> Vec<Option<BaseKind>> {
        if let Some(kind) = self.listed.get(name) {
            return vec![Some(*kind)];
        }
        if self.index.definitions_of(name).next().is_some() {
            let classes = self.classes_named(name, heir);
            return classes
                .map(|class| self.settled(class).map(BaseKind::Only))
                .collect();
        }
        if !self.index.variables_of(name).is_empty() {
            return Vec::new();
        }
        vec![None]
    }

    fn is_meta(&self, class: &Definition) -> bool {
        class.name.ends_with(META) && class.bases.iter().all(|base| self.is_meta_base(base))
    }

    fn is_meta_base(&self, base: &Base) -> bool {
        if self.kind_named(&base.names, None) == Some(BaseKind::Mixin) {
            return true;
        }
        let owners = base.names.iter().map(|name| name.strip_suffix(META));
        let owners: Option<Vec<String>> = owners.map(|name| name.map(str::to_owned)).collect();
        owners.is_some_and(|owners| {
            self.kind_named(&owners, None) == Some(BaseKind::Only(Kind::Model))
        })
    }
}

fn may_inherit(index: &ProjectIndex, heir: DefinitionId, base: DefinitionId) -> bool {
    let (class, other) = (index.definition(heir), index.definition(base));
    class.name != other.name || class.file != other.file || base < heir
}

fn is_declaration(file: &FileContext<'_>, statement: NodeId, kind: Kind) -> bool {
    let NodeKind::Stmt(written) = file.ast.kind(statement) else {
        return false;
    };
    match written {
        Stmt::Pass | Stmt::ClassDef { .. } => true,
        Stmt::Expr { value } => file.ast.constant(*value).is_some(),
        Stmt::Assign { value, .. }
        | Stmt::AnnAssign {
            value: Some(value), ..
        } => !holds_behavior(file, *value),
        Stmt::AnnAssign { value: None, .. } => true,
        Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. } => {
            kind == Kind::Protocol && is_stub(file, file.ast.list(*body))
        }
        Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::AugAssign { .. }
        | Stmt::For { .. }
        | Stmt::AsyncFor { .. }
        | Stmt::While { .. }
        | Stmt::If { .. }
        | Stmt::With { .. }
        | Stmt::AsyncWith { .. }
        | Stmt::Match { .. }
        | Stmt::Raise { .. }
        | Stmt::Try { .. }
        | Stmt::TryStar { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::ImportFrom { .. }
        | Stmt::Global { .. }
        | Stmt::Nonlocal { .. }
        | Stmt::Break
        | Stmt::Continue => false,
    }
}

fn holds_behavior(file: &FileContext<'_>, value: NodeId) -> bool {
    let NodeKind::Expr(value) = file.ast.kind(value) else {
        return false;
    };
    if let Expr::Call { func, .. } = value {
        return DESCRIPTORS.iter().any(|name| denotes(file, *func, name));
    }
    matches!(value, Expr::Lambda { .. })
}

fn denotes(file: &FileContext<'_>, node: NodeId, name: &str) -> bool {
    let names = file.semantic.qualified_names(file.ast, Place::file(node));
    names.iter().any(|one| one.is(name))
}

fn is_stub(file: &FileContext<'_>, body: &[NodeId]) -> bool {
    let written = body.iter().filter(|node| !is_text(file.ast, **node));
    let written: Vec<NodeId> = written.copied().collect();
    let [only] = written.as_slice() else {
        return written.is_empty();
    };
    let NodeKind::Stmt(only) = file.ast.kind(*only) else {
        return false;
    };
    if let Stmt::Expr { value } = only {
        return matches!(file.ast.constant(*value), Some(Constant::Ellipsis));
    }
    if let Stmt::Raise { exc: Some(exc), .. } = only {
        let raised = if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(*exc) {
            *func
        } else {
            *exc
        };
        return denotes(file, raised, NOT_IMPLEMENTED);
    }
    matches!(only, Stmt::Pass)
}

fn is_text(ast: &Ast, statement: NodeId) -> bool {
    matches!(ast.kind(statement), NodeKind::Stmt(Stmt::Expr { value })
        if matches!(ast.constant(*value), Some(Constant::Text(_))))
}
