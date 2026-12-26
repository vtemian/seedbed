use std::collections::HashSet;

use seedbed_project::{CallSite, DefinitionKind, FileId, ProjectIndex};

use super::assignment;
use crate::run::ProjectContext;

const ROUTE: &str = "starlette.routing.Route";
const PROJECT_ROUTE: &str = "Route";
const ROUTERS: [&str; 2] = ["fastapi.APIRouter", "fastapi.routing.APIRouter"];
const REGISTER: &str = "add_api_route";
const PROJECT_ERROR: &str = "error_response";
const EXCEPTIONS: [&str; 3] = [
    "fastapi.HTTPException",
    "fastapi.exceptions.HTTPException",
    "starlette.exceptions.HTTPException",
];
const RESPONSE_MODULES: [&str; 3] = ["fastapi", "fastapi.responses", "starlette.responses"];
const RESPONSES: [&str; 6] = [
    "HTMLResponse",
    "JSONResponse",
    "ORJSONResponse",
    "PlainTextResponse",
    "Response",
    "UJSONResponse",
];

pub(super) type Nodes = HashSet<(FileId, u32)>;

pub(super) struct Calls {
    pub(super) routes: Nodes,
    pub(super) routers: Nodes,
    pub(super) registrations: Nodes,
    pub(super) exceptions: Nodes,
    pub(super) errors: Nodes,
    pub(super) responses: Nodes,
    pub(super) are_half_read: bool,
}

impl Calls {
    pub(super) fn new(project: &ProjectContext<'_>) -> Self {
        let index = project.index;
        let mut rows = nodes(index, &[ROUTE.to_owned()]);
        let own = defined(index, DefinitionKind::Class, PROJECT_ROUTE);
        rows.extend(nodes(index, &own));
        let routers = ROUTERS.map(str::to_owned);
        let registering = registering(project, &routers);
        let mut looked_up = own.iter().chain(&routers).chain(&registering);
        let are_half_read =
            index.is_half_read(ROUTE) || looked_up.any(|name| index.is_half_read(name));
        let responses = RESPONSE_MODULES
            .iter()
            .flat_map(|module| RESPONSES.map(|class| format!("{module}.{class}")));
        let responses: Vec<String> = responses.collect();
        let errors = defined(index, DefinitionKind::Function, PROJECT_ERROR);
        Self {
            routes: rows,
            routers: nodes(index, &routers),
            registrations: nodes(index, &registering),
            exceptions: nodes(index, &EXCEPTIONS.map(str::to_owned)),
            errors: nodes(index, &errors),
            responses: nodes(index, &responses),
            are_half_read,
        }
    }
}

fn sites<'index>(
    index: &'index ProjectIndex,
    names: &'index [String],
) -> impl Iterator<Item = &'index CallSite> {
    names.iter().flat_map(|name| index.calls(name))
}

fn nodes(index: &ProjectIndex, names: &[String]) -> Nodes {
    sites(index, names)
        .map(|site| (site.file, site.node.0))
        .collect()
}

fn defined(index: &ProjectIndex, kind: DefinitionKind, name: &str) -> Vec<String> {
    let mut found: Vec<String> = index
        .definitions()
        .filter(|(_, one)| one.kind == kind)
        .filter(|(_, one)| one.name.rsplit('.').next() == Some(name))
        .map(|(_, one)| one.name.clone())
        .collect();
    found.sort_unstable();
    found.dedup();
    found
}

fn registering(project: &ProjectContext<'_>, routers: &[String]) -> Vec<String> {
    let index = project.index;
    let mut found = Vec::new();
    for site in sites(index, routers) {
        let ast = project.files[site.file.at()].ast;
        let names = ast
            .parent(site.node)
            .and_then(|parent| assignment(ast, parent));
        let Some((names, _)) = names.filter(|_| site.function.is_none()) else {
            continue;
        };
        let module = index.graph().name(index.file(site.file).module);
        let registered = names
            .iter()
            .map(|name| format!("{module}.{name}.{REGISTER}"));
        found.extend(registered);
    }
    found.sort_unstable();
    found.dedup();
    found
}
