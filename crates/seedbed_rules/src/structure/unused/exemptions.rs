use std::collections::{HashMap, HashSet};

use seedbed_project::{
    Definition, DefinitionId, FileId, ProjectIndex, Resolved, Unread, UnreadKind,
};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::run::{self, FileContext, ProjectContext};
use crate::structure::bases::{
    ANNOTATED, ATTRS_CLASSES, CHOICES, DATACLASSES, FRAMEWORKS, MODELS, PROTOCOLS, SCHEMAS,
};
use crate::structure::function::is_stub;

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
const REGISTERING_NAMES: &[&str] = &[
    "field_serializer",
    "field_validator",
    "model_serializer",
    "model_validator",
    "root_validator",
    "serializer",
    "validator",
];
const INSTALLED_APPS: &str = "INSTALLED_APPS";
const META: &str = "Meta";
const MODEL_CONFIG: &str = "model_config";

pub(super) struct Exemptions<'run> {
    project: &'run ProjectContext<'run>,
    definitions: HashMap<(FileId, u32), DefinitionId>,
    annotated: HashSet<DefinitionId>,
    declarative: HashSet<DefinitionId>,
    type_decorators: HashSet<DefinitionId>,
    configured: HashSet<String>,
}

impl<'run> Exemptions<'run> {
    pub(super) fn new(project: &'run ProjectContext<'run>) -> Self {
        let index = project.index;
        let doubtful = index.doubtful();
        let mut annotated = index.descendants(ANNOTATED);
        annotated.extend(&doubtful);
        let records = index
            .definitions()
            .filter(|(_, one)| is_decorated(one, DATACLASSES) || is_protocol(one));
        annotated.extend(records.map(|(id, _)| id));
        let mut declarative = index.descendants(&[SCHEMAS, MODELS, CHOICES, FRAMEWORKS].concat());
        declarative.extend(&doubtful);
        let attrs = index
            .definitions()
            .filter(|(_, one)| is_decorated(one, ATTRS_CLASSES));
        declarative.extend(attrs.map(|(id, _)| id));
        let mut type_decorators = index.descendants(TYPE_DECORATORS);
        type_decorators.extend(&doubtful);
        Self {
            project,
            definitions: index
                .definitions()
                .map(|(id, one)| ((one.file, one.node.0), id))
                .collect(),
            annotated,
            declarative,
            type_decorators,
            configured: configured(project),
        }
    }

    pub(super) fn hold(&self, unread: &Unread) -> bool {
        if unread.name.starts_with("__") && unread.name.ends_with("__") {
            return true;
        }
        if is_in_meta(self.file(unread.file).ast, unread.node) {
            return true;
        }
        match unread.kind {
            UnreadKind::Attribute => self.is_session_option(unread),
            UnreadKind::Class => self.is_configured(unread),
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
        let is_config = unread.name == MODEL_CONFIG && class_around(ast, unread.node).is_some();
        is_config
            || self.is_in(unread, &self.declarative)
            || (is_annotated && self.is_in(unread, &self.annotated))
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
        has_no_body(file, function)
            && (run::is_stub(file.place.path)
                || is_decorated(definition, OVERLOADS)
                || is_in_protocol())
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

fn is_decorated(definition: &Definition, names: &[&str]) -> bool {
    let is_named = |name: &String| names.contains(&name.as_str());
    let mut found = definition.decorators.iter();
    found.any(|one| one.is_half_read || one.names.iter().any(is_named))
}

fn is_protocol(definition: &Definition) -> bool {
    let is_named = |name: &String| PROTOCOLS.contains(&name.as_str());
    let mut found = definition.bases.iter();
    found.any(|one| one.is_half_read || one.names.iter().any(is_named))
}

fn registers(decorator: &str) -> bool {
    let (owner, name) = match decorator.rsplit_once('.') {
        Some((owner, name)) => (Some(owner), name),
        None => (None, decorator),
    };
    let is_method = owner.is_some() && REGISTERING_METHODS.contains(&name);
    is_method || decorator == FIXTURE || REGISTERING_NAMES.contains(&name)
}

fn class_around(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let class = ast.enclosing_class(node)?;
    let function = ast.enclosing_function(node);
    let is_nearest = function.is_none_or(|function| ast.position(function) < ast.position(class));
    is_nearest.then_some(class)
}

fn is_in_meta(ast: &Ast, node: NodeId) -> bool {
    let mut next = Some(node);
    while let Some(node) = next {
        if is_nested_meta(ast, node) {
            return true;
        }
        next = ast.enclosing_class(node);
    }
    false
}

fn is_nested_meta(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Stmt(Stmt::ClassDef { name, .. })
        if ast.identifier(*name) == META)
        && class_around(ast, node).is_some()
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

fn has_no_body(file: &FileContext<'_>, function: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
        file.ast.kind(function)
    else {
        return false;
    };
    is_stub(file, file.ast.list(*body))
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
        for node in ast.of_kind(NodeType::Constant) {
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
