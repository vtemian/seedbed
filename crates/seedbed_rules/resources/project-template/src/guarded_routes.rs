use std::collections::HashSet;

use seedbed_rules::project::{DefinitionId, DefinitionKind, Role};
use seedbed_rules::semantic::Place;
use seedbed_rules::syntax::{Expr, NodeId, NodeKind, NodeType, call, written};
use seedbed_rules::{Check, FileContext, Origin, ProjectContext, ProjectDiagnostics, Rule};

const REGISTER: &str = "add_api_route";
const GUARDS: [&str; 2] = ["app.guards.signed_in", "app.guards.admin"];

pub(crate) const GUARDED_ROUTES: Rule = Rule {
    name: "guarded-routes",
    summary: "a route whose endpoint calls no guard",
    advice: "call a guard of app.guards in the endpoint, or allow the endpoint with a reason",
    origin: Origin::House,
    exempt_roles: &[Role::Test],
    check: Check::Project(check),
};

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let calls = GUARDS.iter().flat_map(|guard| project.index.calls(guard));
    let guarded: HashSet<DefinitionId> = calls.filter_map(|site| site.function).collect();
    for file in &project.files {
        for node in file.ast.of_kind(NodeType::Call) {
            if let Some(endpoint) = registered(file, node) {
                check_endpoint(project, file, endpoint, &guarded, found);
            }
        }
    }
}

fn registered(file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
    let call = call(file.ast, node)?;
    let NodeKind::Expr(Expr::Attribute { attr, .. }) = file.ast.kind(call.func) else {
        return None;
    };
    if file.ast.identifier(*attr) != REGISTER {
        return None;
    }
    call.argument("endpoint", 1)
}

fn check_endpoint(
    project: &ProjectContext<'_>,
    file: &FileContext<'_>,
    endpoint: NodeId,
    guarded: &HashSet<DefinitionId>,
    found: &mut ProjectDiagnostics,
) {
    let shown = written(file.ast, endpoint);
    let mut functions = project.definitions_at(file, Place::file(endpoint));
    functions.retain(|(_, one)| one.kind == DefinitionKind::Function);
    if functions.is_empty() {
        let message = format!("endpoint {shown} is not a function of this project");
        found.push_named(file, endpoint, &shown, message);
    } else if functions.iter().any(|(id, _)| !guarded.contains(id)) {
        let message = format!("endpoint {shown} calls no guard");
        found.push_named(file, endpoint, &shown, message);
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;
    use std::path::PathBuf;
    use std::{env, fs, process};

    use seedbed_cli::{Session, Status, execute};

    use super::GUARDED_ROUTES;

    const CONFIG: &str =
        "[project]\nrequires-python = \">=3.12\"\n[tool.seedbed]\nsource = [\"src\"]\n";
    const GUARDS: &str = "def signed_in(request: object) -> None:\n    print(request)\n";
    const ROUTES: &str =
        "from app import views\n\nrouter = object()\nrouter.add_api_route(\"/\", views.home)\n";
    const STARRED: &str =
        "from app.views import *\n\nrouter = object()\nrouter.add_api_route(\"/\", home)\n";
    const OPEN: &str = "def home(request: object) -> None:\n    print(request)\n";
    const GUARDED: &str = "from app import guards\n\n\ndef home(request: object) -> None:\n    guards.signed_in(request)\n";

    fn project(name: &str, tables: &str, (routes, views): (&str, &str)) -> PathBuf {
        let root = env::temp_dir().join(format!("guarded_routes_{}_{name}", process::id()));
        let app = root.join("src/app");
        fs::create_dir_all(&app).expect("writable");
        fs::write(root.join("pyproject.toml"), format!("{CONFIG}{tables}")).expect("writable");
        fs::write(app.join("guards.py"), GUARDS).expect("writable");
        fs::write(app.join("routes.py"), routes).expect("writable");
        fs::write(app.join("views.py"), views).expect("writable");
        root
    }

    fn findings(name: &str, tables: &str, modules: (&str, &str)) -> Vec<String> {
        let root = project(name, tables, modules);
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let session = Session {
            arguments: &[OsString::from("check")],
            folder: &root,
            ci: true,
            out: &mut out,
            err: &mut err,
        };
        let status = execute(session, &[&GUARDED_ROUTES]);
        fs::remove_dir_all(&root).expect("removable");
        assert_ne!(status, Status::Failed, "{}", String::from_utf8_lossy(&err));
        let out = String::from_utf8(out).expect("UTF-8");
        let own = out.lines().filter(|row| row.contains(GUARDED_ROUTES.name));
        own.map(str::to_owned).collect()
    }

    #[test]
    fn an_endpoint_without_a_guard_is_reported_where_it_is_registered() {
        assert_eq!(
            findings("open", "", (ROUTES, OPEN)),
            ["src/app/routes.py:4:27: guarded-routes: endpoint views.home calls no guard"]
        );
    }

    #[test]
    fn an_endpoint_that_does_not_resolve_is_reported() {
        assert_eq!(
            findings("missing", "", (ROUTES, "__all__: list[str] = []\n")),
            [
                "src/app/routes.py:4:27: guarded-routes: endpoint views.home is not a function of this project"
            ]
        );
    }

    #[test]
    fn an_endpoint_that_calls_a_guard_passes() {
        assert!(findings("guarded", "", (ROUTES, GUARDED)).is_empty());
    }

    #[test]
    fn an_endpoint_from_a_star_import_is_followed() {
        assert!(findings("star_guarded", "", (STARRED, GUARDED)).is_empty());
        assert_eq!(
            findings("star_open", "", (STARRED, OPEN)),
            ["src/app/routes.py:4:27: guarded-routes: endpoint home calls no guard"]
        );
    }

    #[test]
    fn an_allowed_endpoint_passes() {
        let tables = "[tool.seedbed.allow.guarded-routes]\n\"src/app/routes.py::views.home\" = \"a public page\"\n";
        assert!(findings("allowed", tables, (ROUTES, OPEN)).is_empty());
    }
}
