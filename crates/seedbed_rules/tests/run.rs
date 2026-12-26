#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::fs;
    use std::io;
    use std::num::NonZero;
    use std::path::{Path, PathBuf};
    use std::sync::{Condvar, Mutex};
    use std::thread;
    use std::time::{Duration, Instant};

    use seedbed_project::{Config, ProjectError, Role, SourceFile, Tree};
    use seedbed_python::{Expr, NodeKind, TextRange};
    use seedbed_python_ast::Position;
    use seedbed_python_semantic::Place;
    use seedbed_rules::{
        Check, Diagnostics, FileContext, Origin, ProjectContext, ProjectDiagnostics, Report, Rule,
        Runner, all,
    };

    const FUNCTIONS: Rule = rule("functions", &[], Check::File(functions));
    const FUNCTIONS_OUTSIDE_TESTS: Rule = rule(
        "functions-outside-tests",
        &[Role::Test],
        Check::File(functions),
    );
    const FILES: Rule = rule("files", &[], Check::Project(files));
    const FILES_OUTSIDE_TESTS: Rule =
        rule("files-outside-tests", &[Role::Test], Check::Project(files));
    const UNORDERED: Rule = rule("unordered", &[], Check::File(unordered));
    const PANICKING: Rule = rule("panicking", &[], Check::File(panicking));

    const CALLS: Rule = rule("calls", &[], Check::File(calls));
    const PROJECT_CALLS: Rule = rule("project-calls", &[], Check::Project(project_calls));
    const CALLERS: Rule = rule("callers", &[], Check::Project(callers));
    const AT_IMPORT: Rule = rule("at-import", &[], Check::File(at_import));
    const RANGED: Rule = rule("ranged", &[], Check::File(ranged));
    const PATHS: Rule = rule("paths", &[Role::Test], Check::Project(paths));
    const CONSTANTS: Rule = rule("constants", &[], Check::File(constants));
    const FIRST_TO_MEET: Rule = rule("first-to-meet", &[], Check::Project(meets));
    const SECOND_TO_MEET: Rule = rule("second-to-meet", &[], Check::Project(meets));
    const ANNOTATED: &[u8] = b"class C:\n    field: build()\n";

    static ARRIVED: Mutex<usize> = Mutex::new(0);
    static ARRIVAL: Condvar = Condvar::new();

    const fn rule(name: &'static str, exempt_roles: &'static [Role], check: Check) -> Rule {
        Rule {
            name,
            summary: "",
            advice: "",
            origin: Origin::House,
            exempt_roles,
            check,
        }
    }

    fn functions(file: &FileContext<'_>, found: &mut Diagnostics) {
        for function in file.ast.functions() {
            let name = file.ast.function_name(function).unwrap_or_default();
            found.push(file, function, name.into_owned());
        }
    }

    fn files(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        for file in &project.files {
            let message = format!("one of {}", project.files.len());
            found.push(file, file.ast.root(), message);
        }
    }

    fn meets(_project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        let mut arrived = ARRIVED.lock().expect("not poisoned");
        *arrived += 1;
        ARRIVAL.notify_all();
        let patience = Duration::from_secs(20);
        let waited = ARRIVAL.wait_timeout_while(arrived, patience, |arrived| *arrived < 2);
        let (arrived, _) = waited.expect("not poisoned");
        let position = Position { line: 1, column: 1 };
        found.push_path("a.py", position, format!("{arrived} at once"));
    }

    fn unordered(file: &FileContext<'_>, found: &mut Diagnostics) {
        if file.place.path.ends_with("0.py") {
            thread::sleep(Duration::from_millis(5));
        }
        for (at, message) in [(4, "late"), (0, "b"), (0, "a")] {
            let range = TextRange { start: at, end: at };
            found.push_range(&file.place, range, message.to_owned());
        }
    }

    fn panicking(file: &FileContext<'_>, _found: &mut Diagnostics) {
        assert!(!file.place.path.ends_with("7.py"), "the rule went wrong");
    }

    fn calls(file: &FileContext<'_>, found: &mut Diagnostics) {
        for node in file.ast.nodes() {
            let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(node) else {
                continue;
            };
            let place = Place::file(*func);
            if let Some(name) = file.semantic.qualified_name(file.ast, place) {
                found.push(file, node, name.path);
            }
        }
    }

    fn project_calls(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        for file in &project.files {
            calls(file, found);
        }
    }

    fn callers(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        for (_, definition) in project.index.definitions() {
            for call in project.index.calls(&definition.name) {
                let file = &project.files[call.file.at()];
                assert_eq!(project.index.file(call.file).path, file.place.path);
                found.push(file, call.node, definition.name.clone());
            }
        }
    }

    fn at_import(file: &FileContext<'_>, found: &mut Diagnostics) {
        for node in file.ast.nodes() {
            let NodeKind::Expr(Expr::Call { .. }) = file.ast.kind(node) else {
                continue;
            };
            let runs = file.semantic.runs_on_import(Place::file(node));
            found.push(file, node, runs.to_string());
        }
    }

    fn ranged(file: &FileContext<'_>, found: &mut Diagnostics) {
        let range = TextRange { start: 4, end: 5 };
        found.push_range_named(&file.place, range, "x", "quoted".to_owned());
    }

    fn paths(_project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        for path in ["a.py", "b.py", "c.toml"] {
            let position = Position { line: 1, column: 1 };
            found.push_path(path, position, "named".to_owned());
        }
    }

    fn constants(file: &FileContext<'_>, found: &mut Diagnostics) {
        let mut nodes: Vec<_> = file
            .ast
            .nodes()
            .filter(|node| matches!(file.ast.kind(*node), NodeKind::Expr(Expr::Constant { .. })))
            .collect();
        nodes.reverse();
        for node in nodes {
            found.push(file, node, "constant".to_owned());
        }
    }

    fn project(name: &str, files: &[(&str, &[u8])]) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        fs::create_dir_all(&root).expect("the folder is writable");
        for (path, source) in files {
            fs::write(root.join(path), source).expect("the file is writable");
        }
        root
    }

    fn run(
        root: &Path,
        files: &[(&str, Role)],
        rules: &[&'static Rule],
    ) -> Result<Report, ProjectError> {
        run_as(root, "", files, rules)
    }

    fn run_as(
        root: &Path,
        metadata: &str,
        files: &[(&str, Role)],
        rules: &[&'static Rule],
    ) -> Result<Report, ProjectError> {
        let text = format!("{metadata}[tool.seedbed]\nsource = [\".\"]\n");
        let config = Config::parse(&text).expect("valid");
        let runner = Runner {
            root,
            config: &config,
            rules,
        };
        let files = files.iter().map(|(path, role)| SourceFile {
            path: (*path).to_owned(),
            role: *role,
        });
        runner.run(files.collect(), &Tree::new(root, &config)?)
    }

    fn rows(report: &Report) -> Vec<String> {
        report
            .diagnostics
            .iter()
            .map(|found| {
                format!(
                    "{}:{}:{}: {}: {}",
                    report.path(found.path),
                    found.position.line,
                    found.position.column,
                    found.rule,
                    found.message
                )
            })
            .collect()
    }

    fn numbered(count: usize) -> Vec<String> {
        (0..count).map(|number| format!("{number:03}.py")).collect()
    }

    #[test]
    fn findings_are_ordered_by_path_position_rule_and_message() {
        let names = numbered(200);
        let sources: Vec<(&str, &[u8])> = names
            .iter()
            .map(|name| (name.as_str(), b"def f(): pass\n".as_slice()))
            .collect();
        let root = project("ordered", &sources);
        let backwards: Vec<(&str, Role)> = names
            .iter()
            .rev()
            .map(|name| (name.as_str(), Role::Production))
            .collect();
        let expected: Vec<String> = names
            .iter()
            .flat_map(|name| {
                [
                    format!("{name}:1:1: files: one of 200"),
                    format!("{name}:1:1: functions: f"),
                    format!("{name}:1:1: unordered: a"),
                    format!("{name}:1:1: unordered: b"),
                    format!("{name}:1:5: unordered: late"),
                ]
            })
            .collect();
        for _ in 0..5 {
            let report = run(&root, &backwards, &[&UNORDERED, &FUNCTIONS, &FILES]);
            assert_eq!(rows(&report.expect("readable")), expected);
        }
    }

    #[test]
    fn a_project_rule_reads_the_index_and_only_a_full_run_builds_it() {
        let root = project(
            "indexed",
            &[
                ("a.py", b"def f(): pass\n"),
                ("b.py", b"import a as c\n\nc.f()\n"),
                ("c.py", b"from a import f\nx = f()\n"),
            ],
        );
        let files = ["c.py", "b.py", "a.py"].map(|path| (path, Role::Production));
        let report = run(&root, &files, &[&CALLERS]).expect("readable");
        assert_eq!(
            rows(&report),
            ["b.py:3:1: callers: a.f", "c.py:2:5: callers: a.f"]
        );
        assert!(report.timings.index > Duration::ZERO);
        let runner = Runner {
            root: &root,
            config: &Config::parse("[tool.seedbed]\nsource = [\".\"]\n").expect("valid"),
            rules: &[&CALLERS],
        };
        let part = runner.run_part(report.files).expect("readable");
        assert_eq!(rows(&part), [""; 0]);
        assert_eq!(part.timings.index, Duration::ZERO);
    }

    #[test]
    fn project_rules_run_beside_each_other_and_report_the_time_each_took() {
        if thread::available_parallelism().map_or(1, NonZero::get) < 2 {
            let _unused = io::Write::write_all(
                &mut io::stderr(),
                b"skipped: project rules run side by side only on two CPUs or more\n",
            );
            return;
        }
        let root = project("beside", &[("a.py", b"a\n"), ("b.py", b"b\n")]);
        let files = ["a.py", "b.py"].map(|path| (path, Role::Production));
        let report = run(&root, &files, &[&SECOND_TO_MEET, &FIRST_TO_MEET]).expect("readable");
        assert_eq!(
            rows(&report),
            [
                "a.py:1:1: first-to-meet: 2 at once",
                "a.py:1:1: second-to-meet: 2 at once"
            ]
        );
        assert_eq!(report.timings.workers, 2);
    }

    #[test]
    fn file_and_project_rules_read_the_qualified_name_of_a_call() {
        let root = project(
            "qualified",
            &[("a.py", b"import subprocess as sp\nsp.run([])\n")],
        );
        let report = run(
            &root,
            &[("a.py", Role::Production)],
            &[&CALLS, &PROJECT_CALLS],
        );
        assert_eq!(
            rows(&report.expect("readable")),
            [
                "a.py:2:1: calls: subprocess.run",
                "a.py:2:1: project-calls: subprocess.run",
            ]
        );
    }

    #[test]
    fn annotations_are_deferred_from_python_3_14_on() {
        let root = project("annotations", &[("a.py", ANNOTATED)]);
        let cases = [
            ("", true),
            ("[project]\nrequires-python = \">=3.13\"\n", true),
            ("[project]\nrequires-python = \"<4\"\n", true),
            ("[project]\nrequires-python = \">=3.14\"\n", false),
            ("[project]\nrequires-python = \"~=3.15\"\n", false),
            ("[project]\nrequires-python = \">=4.0\"\n", false),
        ];
        for (metadata, runs) in cases {
            let report = run_as(
                &root,
                metadata,
                &[("a.py", Role::Production)],
                &[&AT_IMPORT],
            );
            assert_eq!(
                rows(&report.expect("readable")),
                [format!("a.py:2:12: at-import: {runs}")],
                "{metadata:?}"
            );
        }
    }

    #[test]
    fn no_other_rule_reads_a_refused_file() {
        let root = project(
            "refused",
            &[
                ("a.py", b"def run() -> None: pass\n"),
                ("b.py", b"def g(): pass\nx = = 1\n"),
            ],
        );
        let mut rules = vec![&FUNCTIONS, &FILES];
        rules.extend(all());
        let files = [("a.py", Role::Production), ("b.py", Role::Production)];
        let report = run(&root, &files, &rules).expect("readable");
        assert_eq!(
            rows(&report),
            [
                "a.py:1:1: functions: run",
                "b.py:2:1: syntax-error: invalid syntax",
            ]
        );
    }

    #[test]
    fn a_rule_reports_nothing_in_a_file_with_an_exempt_role() {
        let root = project(
            "roles",
            &[("a.py", b"def f(): pass\n"), ("b.py", b"def g(): pass\n")],
        );
        let files = [("a.py", Role::Test), ("b.py", Role::Production)];
        let rules = [&FUNCTIONS_OUTSIDE_TESTS, &FILES_OUTSIDE_TESTS];
        let report = run(&root, &files, &rules).expect("readable");
        assert_eq!(
            rows(&report),
            [
                "b.py:1:1: files-outside-tests: one of 2",
                "b.py:1:1: functions-outside-tests: g",
            ]
        );
    }

    #[test]
    fn an_unreadable_file_is_an_error() {
        let root = project("unreadable", &[("a.py", b"")]);
        let files = [
            ("a.py", Role::Production),
            ("missing.py", Role::Production),
            ("no.py", Role::Production),
        ];
        let Err(ProjectError::Unreadable { path, .. }) = run(&root, &files, all()) else {
            panic!("the missing file is not reported");
        };
        assert_eq!(path, root.join("missing.py"));
    }

    #[test]
    #[should_panic(expected = "the rule went wrong")]
    fn a_panic_in_a_rule_reaches_the_caller() {
        let names = numbered(20);
        let sources: Vec<(&str, &[u8])> = names
            .iter()
            .map(|name| (name.as_str(), b"".as_slice()))
            .collect();
        let root = project("panicking", &sources);
        let files: Vec<(&str, Role)> = names
            .iter()
            .map(|name| (name.as_str(), Role::Production))
            .collect();
        drop(run(&root, &files, &[&PANICKING]));
    }

    #[test]
    fn a_project_without_files_has_no_findings() {
        let root = project("empty", &[]);
        let report = run(&root, &[], all()).expect("nothing to read");
        assert!(report.diagnostics.is_empty());
    }

    #[test]
    fn every_rule_survives_a_tree_fifty_thousand_nodes_deep() {
        let sum = "x + ".repeat(50_000);
        let attributes = ".x".repeat(50_000);
        let calls = "()".repeat(50_000);
        let mut source = String::new();
        for deep in [
            format!("{sum}x"),
            format!("x{attributes}"),
            format!("x{calls}"),
        ] {
            write!(source, "y = {deep}\ndef f(x):\n    if {deep}:\n        ")
                .expect("a string is writable");
            write!(source, "for y in {deep}:\n            return {deep}\n")
                .expect("a string is writable");
        }
        source.insert_str(0, "from django.conf import settings\n");
        writeln!(source, "z = settings{attributes}").expect("a string is writable");
        let root = project("deep", &[("deep.py", source.as_bytes())]);
        let keys = concat!(
            "[tool.seedbed.owners]\n",
            "sql = [\"sql\"]\n",
            "processes = [\"processes\"]\n",
            "shared = [\"shared\"]\n",
            "[tool.seedbed]\n",
            "settings = \"django.conf.settings\"\n",
            "source = [\".\"]\n",
        );
        let config = Config::parse(keys).expect("valid");
        let tree = Tree::new(&root, &config).expect("readable");
        let runner = Runner {
            root: &root,
            config: &config,
            rules: all(),
        };
        let files = vec![SourceFile {
            path: "deep.py".to_owned(),
            role: Role::Production,
        }];
        let started = Instant::now();
        let report = runner.run(files, &tree).expect("readable");
        assert!(started.elapsed() < Duration::from_mins(1));
        let nested = rows(&report)
            .iter()
            .filter(|row| row.ends_with("nesting: control flow nested deeper than 1 in f"))
            .count();
        assert_eq!(nested, 3);
        assert!(!rows(&report).iter().any(|row| row.contains("syntax-error")));
    }

    #[test]
    fn many_interpolated_triple_quotes_on_one_line_are_scanned_in_linear_time() {
        let pieces = "'\\\"\\\"\\\"{', ".repeat(20_000);
        let source = format!("x = [{pieces}]\ny = '\\\"\\\"\\\"{{'\n");
        let root = project("quoted", &[("quoted.py", source.as_bytes())]);
        let rules: Vec<&Rule> = all()
            .iter()
            .copied()
            .filter(|rule| rule.name == "interpolated-docstring")
            .collect();
        let started = Instant::now();
        let report = run(&root, &[("quoted.py", Role::Production)], &rules).expect("readable");
        assert!(started.elapsed() < Duration::from_secs(5));
        assert_eq!(report.diagnostics.len(), 2);
    }

    #[test]
    fn many_findings_on_one_line_are_placed_in_linear_time() {
        let source = format!("\u{feff}{}\n", "\"é\";".repeat(40_000));
        let root = project("one_line", &[("line.py", source.as_bytes())]);
        let mut rules: Vec<&Rule> = all()
            .iter()
            .copied()
            .filter(|rule| rule.name == "no-docstrings")
            .collect();
        rules.push(&CONSTANTS);
        let started = Instant::now();
        let report = run(&root, &[("line.py", Role::Production)], &rules).expect("readable");
        assert!(started.elapsed() < Duration::from_secs(5));
        let columns: Vec<usize> = report
            .diagnostics
            .iter()
            .map(|found| found.position.column)
            .collect();
        let expected: Vec<usize> = (0..40_000).flat_map(|number| [4 * number + 1; 2]).collect();
        assert_eq!(columns, expected);
    }

    #[cfg(unix)]
    #[test]
    fn a_source_file_that_is_a_link_or_not_a_regular_file_is_not_read() {
        let root = project("special", &[("real", b"x = 1\n")]);
        for name in ["link.py", "pipe.py"] {
            if root.join(name).symlink_metadata().is_ok() {
                fs::remove_file(root.join(name)).expect("removable");
            }
        }
        std::os::unix::fs::symlink("real", root.join("link.py")).expect("linked");
        let made = std::process::Command::new("mkfifo")
            .arg(root.join("pipe.py"))
            .status()
            .expect("mkfifo runs");
        assert!(made.success());
        for (name, why) in [
            ("link.py", "symbolic link"),
            ("pipe.py", "not a regular file"),
        ] {
            let (sent, received) = std::sync::mpsc::channel();
            let folder = root.clone();
            thread::spawn(move || {
                sent.send(run(&folder, &[(name, Role::Production)], all()).map(drop))
            });
            let result = received
                .recv_timeout(Duration::from_secs(10))
                .expect("nothing blocks");
            let Err(ProjectError::Unreadable { reason, .. }) = result else {
                panic!("{name} is read: {result:?}");
            };
            assert!(reason.contains(why), "{reason}");
        }
    }

    #[test]
    fn a_partial_run_names_the_module_a_relative_import_starts_from() {
        let root = project("relative", &[]);
        fs::create_dir_all(root.join("pkg")).expect("writable");
        fs::write(root.join("pkg/__init__.py"), "").expect("writable");
        fs::write(
            root.join("pkg/a.py"),
            "from .config import settings\nX = settings.name\n",
        )
        .expect("writable");
        let text = "[tool.seedbed]\nsource = [\".\"]\nsettings = \"pkg.config.settings\"\n";
        let runner = Runner {
            root: &root,
            config: &Config::parse(text).expect("valid"),
            rules: all(),
        };
        let file = SourceFile {
            path: "pkg/a.py".to_owned(),
            role: Role::Production,
        };
        let report = runner.run_part(vec![file]).expect("readable");
        let found = rows(&report);
        let found: Vec<&String> = found
            .iter()
            .filter(|row| row.contains("import-time-config"))
            .collect();
        assert_eq!(
            found,
            [
                "pkg/a.py:2:5: import-time-config: settings.name: settings read at import time; read it inside the function that needs it"
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn an_unreadable_folder_is_named_and_the_other_guides_are_still_read() {
        use std::os::unix::fs::PermissionsExt;

        let root = project(
            "locked",
            &[("AGENTS.md", b"`src/none.py`\n"), ("a.py", b"x = 1\n")],
        );
        for folder in ["src", "data"] {
            fs::create_dir_all(root.join(folder)).expect("writable");
        }
        let mode = |bits| fs::Permissions::from_mode(bits);
        fs::set_permissions(root.join("data"), mode(0o000)).expect("the mode is set");
        let report = run(&root, &[("a.py", Role::Production)], all());
        fs::set_permissions(root.join("data"), mode(0o755)).expect("the mode is restored");
        let found: Vec<String> = rows(&report.expect("readable"))
            .into_iter()
            .filter(|row| row.contains("doc-paths"))
            .collect();
        assert_eq!(
            found,
            [
                "AGENTS.md:1:1: doc-paths: src/none.py does not exist",
                "data:0:0: doc-paths: cannot be read: Permission denied (os error 13)",
            ]
        );
    }

    #[test]
    fn a_range_can_carry_a_subject_that_an_allow_entry_names() {
        let root = project("ranged", &[("a.py", b"y = x\n")]);
        let files = [("a.py", Role::Production)];
        let report = run(&root, &files, &[&RANGED]).expect("readable");
        assert_eq!(rows(&report), ["a.py:1:5: ranged: quoted"]);
        assert_eq!(report.diagnostics[0].subject.as_deref(), Some("x"));
        let allow = "[tool.seedbed.allow.ranged]\n\"a.py::x\" = \"needed\"\n";
        let config =
            Config::parse(&format!("[tool.seedbed]\nsource = [\".\"]\n{allow}")).expect("valid");
        let runner = Runner {
            root: &root,
            config: &config,
            rules: &[&RANGED],
        };
        let files = vec![SourceFile {
            path: "a.py".to_owned(),
            role: Role::Production,
        }];
        let tree = Tree::new(&root, &config).expect("readable");
        assert!(
            runner
                .run(files, &tree)
                .expect("readable")
                .diagnostics
                .is_empty()
        );
    }

    #[test]
    fn a_path_that_names_a_file_of_the_run_keeps_its_exempt_roles() {
        let root = project("named_roles", &[("a.py", b""), ("b.py", b"")]);
        let files = [("a.py", Role::Test), ("b.py", Role::Production)];
        let report = run(&root, &files, &[&PATHS]).expect("readable");
        assert_eq!(
            rows(&report),
            ["b.py:1:1: paths: named", "c.toml:1:1: paths: named"]
        );
    }

    #[test]
    fn a_two_part_rule_reports_stale_entries_only_where_it_could_match() {
        let sources: [(&str, &[u8]); 3] = [
            ("run.py", b"import subprocess\n"),
            ("clean.py", b"x = 1\n"),
            ("broken.py", b"x = = 1\n"),
        ];
        let root = project("two_parts", &sources);
        let text = concat!(
            "[tool.seedbed]\nsource = [\".\"]\n",
            "[tool.seedbed.owners]\nprocesses = [\"gone.py\"]\n",
            "[tool.seedbed.allow.process-starts]\n",
            "\"run.py\" = \"needed\"\n",
            "\"clean.py\" = \"needed\"\n",
            "\"pyproject.toml\" = \"needed\"\n",
        );
        let config = Config::parse(text).expect("valid");
        let rules: Vec<&Rule> = all()
            .iter()
            .copied()
            .filter(|rule| rule.name == "process-starts" || rule.name == "syntax-error")
            .collect();
        let runner = Runner {
            root: &root,
            config: &config,
            rules: &rules,
        };
        let files = |names: &[&str]| {
            names
                .iter()
                .map(|name| SourceFile {
                    path: (*name).to_owned(),
                    role: Role::Production,
                })
                .collect::<Vec<_>>()
        };
        let stale = |entry: &str| {
            format!(
                "{entry}:0:0: process-starts: allow entry `{entry}` matches no finding; delete it"
            )
        };
        let tree = Tree::new(&root, &config).expect("readable");
        let whole = runner
            .run(files(&["run.py", "clean.py"]), &tree)
            .expect("readable");
        assert_eq!(rows(&whole), [stale("clean.py")]);
        let refused = runner
            .run(files(&["run.py", "clean.py", "broken.py"]), &tree)
            .expect("readable");
        assert_eq!(
            rows(&refused),
            [
                "broken.py:1:1: syntax-error: invalid syntax".to_owned(),
                stale("clean.py"),
            ]
        );
        let part = runner
            .run_part(files(&["run.py", "clean.py"]))
            .expect("readable");
        assert!(rows(&part).is_empty(), "{:?}", rows(&part));
    }
}
