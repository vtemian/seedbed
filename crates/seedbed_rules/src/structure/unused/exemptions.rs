use std::collections::{HashMap, HashSet};
use std::path::Path;

use seedbed_project::{
    Definition, DefinitionId, FileId, ProjectIndex, Resolved, Unread, UnreadKind,
};
use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::{Ast, Constant};

use super::declarative::{CHOICES, FRAMEWORKS, MODELS, SCHEMAS};
use crate::run::{FileContext, ProjectContext};

const ANNOTATED: &[&str] = &[
    "typing.NamedTuple",
    "typing.TypedDict",
    "typing_extensions.NamedTuple",
    "typing_extensions.TypedDict",
];
const DATACLASSES: &[&str] = &["dataclasses.dataclass", "pydantic.dataclasses.dataclass"];
const PROTOCOLS: &[&str] = &["typing.Protocol", "typing_extensions.Protocol"];
const OVERLOADS: &[&str] = &["typing.overload", "typing_extensions.overload"];
const TYPE_DECORATORS: &[&str] = &[
    "sqlalchemy.TypeDecorator",
    "sqlalchemy.types.TypeDecorator",
    "sqlalchemy.sql.type_api.TypeDecorator",
];
const TYPE_DECORATOR_HOOKS: &[&str] = &[
    "cache_ok",
    "impl",
    "process_bind_param",
    "process_result_value",
];
const MIGRATION_HOOKS: &[&str] = &[
    "branch_labels",
    "depends_on",
    "down_revision",
    "downgrade",
    "revision",
    "upgrade",
];
const SESSION_LIBRARY: &str = "onnxruntime";
const SESSION_OPTIONS: &[&str] = &["inter_op_num_threads", "intra_op_num_threads"];
const REGISTERING_METHODS: &[&str] = &[
    "callback",
    "command",
    "delete",
    "exception_handler",
    "fixture",
    "get",
    "head",
    "listens_for",
    "middleware",
    "on_event",
    "options",
    "patch",
    "post",
    "put",
    "route",
    "task",
    "websocket",
];
const FIXTURE: &str = "fixture";
const REGISTERING_SUFFIXES: &[&str] = &["serializer", "validator"];
const INSTALLED_APPS: &str = "INSTALLED_APPS";
const META: &str = "Meta";

pub(super) struct Exemptions<'run> {
    project: &'run ProjectContext<'run>,
    definitions: HashMap<(FileId, u32), DefinitionId>,
    annotated: HashSet<DefinitionId>,
    declarative: HashSet<DefinitionId>,
    models: HashSet<DefinitionId>,
    type_decorators: HashSet<DefinitionId>,
    configured: HashSet<String>,
}

impl<'run> Exemptions<'run> {
    pub(super) fn new(project: &'run ProjectContext<'run>) -> Self {
        let index = project.index;
        let mut annotated = index.descendants(ANNOTATED);
        let records = index
            .definitions()
            .filter(|(_, one)| is_decorated(one, DATACLASSES) || is_protocol(one));
        annotated.extend(records.map(|(id, _)| id));
        Self {
            project,
            definitions: index
                .definitions()
                .map(|(id, one)| ((one.file, one.node.0), id))
                .collect(),
            annotated,
            declarative: index.descendants(&[SCHEMAS, MODELS, CHOICES, FRAMEWORKS].concat()),
            models: index.descendants(MODELS),
            type_decorators: index.descendants(TYPE_DECORATORS),
            configured: configured(project),
        }
    }

    pub(super) fn hold(&self, unread: &Unread) -> bool {
        if unread.name.starts_with("__") && unread.name.ends_with("__") {
            return true;
        }
        match unread.kind {
            UnreadKind::Attribute => self.is_session_option(unread),
            UnreadKind::Class => {
                self.is_configured(unread) || self.is_model_meta(unread.file, unread.node)
            }
            UnreadKind::Function | UnreadKind::Method | UnreadKind::Property => {
                self.is_configured(unread)
                    || self.is_registered(unread)
                    || self.is_migration_hook(unread)
                    || self.is_type_decorator_hook(unread)
            }
            UnreadKind::Import => false,
            UnreadKind::Variable => {
                self.is_configured(unread)
                    || self.is_field(unread)
                    || self.is_stub_parameter(unread)
                    || self.is_migration_hook(unread)
                    || self.is_type_decorator_hook(unread)
            }
        }
    }

    fn file(&self, id: FileId) -> &FileContext<'run> {
        &self.project.files[id.at()]
    }

    fn id(&self, file: FileId, node: NodeId) -> Option<DefinitionId> {
        self.definitions.get(&(file, node.0)).copied()
    }

    fn definition(&self, file: FileId, node: NodeId) -> Option<&Definition> {
        Some(self.project.index.definition(self.id(file, node)?))
    }

    fn owner(&self, file: FileId, node: NodeId) -> Option<DefinitionId> {
        self.id(file, class_around(self.file(file).ast, node)?)
    }

    fn is_in(&self, unread: &Unread, classes: &HashSet<DefinitionId>) -> bool {
        let owner = self.owner(unread.file, unread.node);
        owner.is_some_and(|owner| classes.contains(&owner))
    }

    fn is_field(&self, unread: &Unread) -> bool {
        let ast = self.file(unread.file).ast;
        let Some(statement) = assignment_to(ast, unread.node) else {
            return false;
        };
        let is_annotated = matches!(ast.kind(statement), NodeKind::Stmt(Stmt::AnnAssign { .. }));
        let is_in_meta = class_around(ast, unread.node)
            .is_some_and(|class| self.is_model_meta(unread.file, class));
        is_in_meta
            || self.is_in(unread, &self.declarative)
            || (is_annotated && self.is_in(unread, &self.annotated))
    }

    fn is_model_meta(&self, file: FileId, class: NodeId) -> bool {
        let is_meta = matches!(
            self.file(file).ast.kind(class),
            NodeKind::Stmt(Stmt::ClassDef { name, .. })
                if self.file(file).ast.identifier(*name) == META
        );
        let model = self.owner(file, class).filter(|_| is_meta);
        model.is_some_and(|model| self.models.contains(&model))
    }

    fn is_stub_parameter(&self, unread: &Unread) -> bool {
        let file = self.file(unread.file);
        let ast = file.ast;
        if !matches!(ast.kind(unread.node), NodeKind::Arg(_)) {
            return false;
        }
        let arguments = ast.parent(unread.node);
        let Some(function) = arguments.and_then(|arguments| ast.parent(arguments)) else {
            return false;
        };
        let Some(definition) = self.definition(unread.file, function) else {
            return false;
        };
        let is_in_protocol = || {
            let owner = self.owner(unread.file, function);
            owner.is_some_and(|owner| is_protocol(self.project.index.definition(owner)))
        };
        has_no_body(ast, function)
            && (is_stub(file.place.path) || is_decorated(definition, OVERLOADS) || is_in_protocol())
    }

    fn is_registered(&self, unread: &Unread) -> bool {
        let definition = self.definition(unread.file, unread.node);
        definition.is_some_and(|definition| {
            let mut names = definition.decorators.iter();
            names.any(|decorator| decorator.written.as_deref().is_some_and(registers))
        })
    }

    fn is_migration_hook(&self, unread: &Unread) -> bool {
        MIGRATION_HOOKS.contains(&unread.name.as_str())
            && is_at_module_level(self.file(unread.file).ast, unread.node)
            && ["revision", "down_revision"]
                .iter()
                .all(|name| binds(self.project.index, unread.file, name))
    }

    fn is_type_decorator_hook(&self, unread: &Unread) -> bool {
        TYPE_DECORATOR_HOOKS.contains(&unread.name.as_str())
            && self.is_in(unread, &self.type_decorators)
    }

    fn is_session_option(&self, unread: &Unread) -> bool {
        let index = self.project.index;
        SESSION_OPTIONS.contains(&unread.name.as_str())
            && index
                .graph()
                .external_imports(index.file(unread.file).module)
                .iter()
                .any(|import| import.name.split('.').next() == Some(SESSION_LIBRARY))
    }

    fn is_configured(&self, unread: &Unread) -> bool {
        if self.configured.is_empty() {
            return false;
        }
        if let Some(definition) = self.definition(unread.file, unread.node) {
            return self.configured.contains(&definition.name);
        }
        let index = self.project.index;
        let module = index.graph().name(index.file(unread.file).module);
        is_at_module_level(self.file(unread.file).ast, unread.node)
            && self
                .configured
                .contains(&format!("{module}.{}", unread.name))
    }
}

fn is_stub(path: &str) -> bool {
    Path::new(path)
        .extension()
        .is_some_and(|extension| extension == "pyi")
}

fn is_decorated(definition: &Definition, names: &[&str]) -> bool {
    let mut found = definition.decorators.iter().flat_map(|one| &one.names);
    found.any(|name| names.contains(&name.as_str()))
}

fn is_protocol(definition: &Definition) -> bool {
    let mut found = definition.bases.iter().flat_map(|one| &one.names);
    found.any(|name| PROTOCOLS.contains(&name.as_str()))
}

fn registers(decorator: &str) -> bool {
    let is_method = decorator
        .rsplit_once('.')
        .is_some_and(|(_, method)| REGISTERING_METHODS.contains(&method));
    is_method
        || decorator == FIXTURE
        || REGISTERING_SUFFIXES
            .iter()
            .any(|suffix| decorator.ends_with(suffix))
}

fn class_around(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let class = ast.enclosing_class(node)?;
    let function = ast.enclosing_function(node);
    let is_nearest = function.is_none_or(|function| ast.position(function) < ast.position(class));
    is_nearest.then_some(class)
}

fn is_at_module_level(ast: &Ast, node: NodeId) -> bool {
    ast.enclosing_class(node).is_none() && ast.enclosing_function(node).is_none()
}

fn assignment_to(ast: &Ast, target: NodeId) -> Option<NodeId> {
    let mut node = target;
    loop {
        let parent = ast.parent(node)?;
        if let NodeKind::Expr(Expr::Tuple { .. } | Expr::List { .. } | Expr::Starred { .. }) =
            ast.kind(parent)
        {
            node = parent;
            continue;
        }
        let is_target = matches!(ast.kind(parent), NodeKind::Stmt(Stmt::Assign { value, .. })
            if value.0 != node.0)
            || matches!(ast.kind(parent), NodeKind::Stmt(Stmt::AnnAssign { target, .. })
                if target.0 == node.0);
        return is_target.then_some(parent);
    }
}

fn has_no_body(ast: &Ast, function: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
        ast.kind(function)
    else {
        return false;
    };
    holds_nothing(ast, *body)
}

fn holds_nothing(ast: &Ast, body: NodeList) -> bool {
    ast.list(body).iter().all(|statement| {
        if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(*statement) {
            return matches!(
                ast.constant(*value),
                Some(Constant::Text(_) | Constant::Ellipsis)
            );
        }
        matches!(ast.kind(*statement), NodeKind::Stmt(Stmt::Pass))
    })
}

fn binds(index: &ProjectIndex, file: FileId, name: &str) -> bool {
    let module = index.graph().name(index.file(file).module);
    let variables = index.variables_of(&format!("{module}.{name}"));
    variables.iter().any(|variable| variable.file == file)
}

fn configured(project: &ProjectContext<'_>) -> HashSet<String> {
    let mut found = HashSet::new();
    for file in settings_files(project.index) {
        let ast = project.files[file.at()].ast;
        for node in ast.nodes() {
            if let Some(Constant::Text(text)) = ast.constant(node)
                && is_dotted_name(&text)
                && let Resolved::Names(names) = project.index.resolve(&text)
            {
                found.extend(names);
            }
        }
    }
    found
}

fn settings_files(index: &ProjectIndex) -> HashSet<FileId> {
    let mut linked: HashMap<FileId, Vec<FileId>> = HashMap::new();
    let mut modules = HashMap::new();
    for (id, file) in index.files() {
        modules.entry(file.module).or_insert_with(Vec::new).push(id);
    }
    for (id, file) in index.files() {
        for star in file
            .stars
            .iter()
            .filter_map(|star| modules.get(star))
            .flatten()
        {
            linked.entry(id).or_default().push(*star);
            linked.entry(*star).or_default().push(id);
        }
    }
    let files = index.files().map(|(id, _)| id);
    let mut waiting: Vec<FileId> = files
        .filter(|id| binds(index, *id, INSTALLED_APPS))
        .collect();
    let mut found = HashSet::new();
    while let Some(id) = waiting.pop() {
        if found.insert(id) {
            waiting.extend(linked.get(&id).into_iter().flatten());
        }
    }
    found
}

fn is_dotted_name(text: &str) -> bool {
    text.contains('.')
        && text.split('.').all(|part| {
            !part.starts_with(char::is_numeric)
                && !part.is_empty()
                && part.chars().all(|one| one == '_' || one.is_alphanumeric())
        })
}
