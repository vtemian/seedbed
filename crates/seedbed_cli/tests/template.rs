#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    const CRATES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/..");
    const TEMPLATE: &str = "seedbed_rules/resources/project-template";
    const REPOSITORY: &str = "git = \"https://github.com/vtemian/seedbed\", rev = \"";
    const REVISION: usize = 40;
    const GUARDED: &str = "from app import guards\n\n\ndef home(request: object) -> None:\n    guards.signed_in(request)\n";
    const OPEN: &str = "def home(request: object) -> None:\n    print(request)\n";
    const ROW: &str =
        "src/app/routes.py:4:27: guarded-routes: endpoint views.home calls no guard\n";

    fn fresh(name: &str) -> PathBuf {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        if folder.exists() {
            fs::remove_dir_all(&folder).expect("the folder is removable");
        }
        fs::create_dir_all(&folder).expect("writable");
        folder
    }

    fn with_paths(manifest: &str) -> String {
        let mut patched = manifest.to_owned();
        for name in ["seedbed_cli", "seedbed_rules"] {
            let pinned = format!("{name} = {{ {REPOSITORY}");
            let (before, rest) = patched.split_once(&pinned).expect("a pinned dependency");
            let (revision, after) = rest.split_once('"').expect("a closed string");
            assert_eq!(revision.len(), REVISION, "{revision}");
            assert!(revision.chars().all(|one| one.is_ascii_hexdigit()));
            let path = fs::canonicalize(Path::new(CRATES).join(name)).expect("a crate");
            patched = format!("{before}{name} = {{ path = {path:?}{after}");
        }
        patched
    }

    fn template() -> PathBuf {
        let from = Path::new(CRATES).join(TEMPLATE);
        let to = fresh("project_template");
        fs::create_dir(to.join("src")).expect("writable");
        for entry in fs::read_dir(from.join("src")).expect("readable") {
            let entry = entry.expect("readable");
            fs::copy(entry.path(), to.join("src").join(entry.file_name())).expect("writable");
        }
        let manifest = fs::read_to_string(from.join("Cargo.toml")).expect("readable");
        fs::write(to.join("Cargo.toml"), with_paths(&manifest)).expect("writable");
        let lock = Path::new(CRATES).join("../Cargo.lock");
        fs::copy(lock, to.join("Cargo.lock")).expect("writable");
        to
    }

    fn cargo(command: &str, crate_folder: &Path, target: &Path) {
        let ran = Command::new(env!("CARGO"))
            .args([command, "--offline", "--quiet", "--target-dir"])
            .arg(target)
            .current_dir(crate_folder)
            .output()
            .expect("cargo runs");
        assert!(
            ran.status.success(),
            "{}{}",
            text(&ran.stdout),
            text(&ran.stderr)
        );
    }

    fn text(bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).into_owned()
    }

    fn project(name: &str, views: &str) -> PathBuf {
        let root = fresh(name);
        let app = root.join("src/app");
        fs::create_dir_all(&app).expect("writable");
        let files = [
            (
                root.join("pyproject.toml"),
                "[project]\nrequires-python = \">=3.12\"\n[tool.seedbed]\nsource = [\"src\"]\n",
            ),
            (
                app.join("guards.py"),
                "def signed_in(request: object) -> None:\n    print(request)\n",
            ),
            (
                app.join("routes.py"),
                "from app import views\n\nrouter = object()\nrouter.add_api_route(\"/\", views.home)\n",
            ),
            (app.join("views.py"), views),
        ];
        for (path, text) in files {
            fs::write(path, text).expect("writable");
        }
        root
    }

    fn ran(binary: &Path, folder: &Path, arguments: &[&str]) -> Output {
        Command::new(binary)
            .args(arguments)
            .current_dir(folder)
            .env_remove("CI")
            .output()
            .expect("the binary runs")
    }

    fn own_rows(output: &Output) -> String {
        let out = text(&output.stdout);
        let rows = out.split_inclusive('\n');
        rows.filter(|row| row.contains("guarded-routes")).collect()
    }

    #[test]
    fn the_template_builds_a_binary_with_every_rule_and_its_own() {
        let crate_folder = template();
        let target = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .parent()
            .expect("a target folder");
        cargo("test", &crate_folder, target);
        cargo("build", &crate_folder, target);
        let binary = target.join("debug").join("project_rules");
        let open = project("template_open", OPEN);

        let listed = text(&ran(&binary, &open, &["list"]).stdout);
        assert!(listed.lines().any(|row| row.starts_with("guarded-routes ")));
        assert!(listed.lines().any(|row| row.starts_with("nesting ")));
        let explained = ran(&binary, &open, &["explain", "guarded-routes"]);
        assert!(text(&explained.stdout).contains("a route whose endpoint calls no guard"));

        let checked = ran(&binary, &open, &["check", "--timings"]);
        assert_eq!(checked.status.code(), Some(1));
        assert_eq!(own_rows(&checked), ROW);
        assert!(text(&checked.stderr).contains("rules"));

        let guarded = project("template_guarded", GUARDED);
        assert_eq!(own_rows(&ran(&binary, &guarded, &["check"])), "");

        assert_eq!(ran(&binary, &open, &["baseline"]).status.code(), Some(0));
        let recorded = ran(&binary, &open, &["check"]);
        assert_eq!(
            recorded.status.code(),
            Some(0),
            "{}",
            text(&recorded.stdout)
        );
    }
}
