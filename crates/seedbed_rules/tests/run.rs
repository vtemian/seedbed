#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::thread;
    use std::time::Duration;

    use seedbed_project::{Config, ProjectError, Role, SourceFile};
    use seedbed_python::TextRange;
    use seedbed_rules::{
        Check, Diagnostics, FileContext, Origin, ProjectContext, Report, Rule, Runner, all,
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
            found.push(file, function, name.to_owned());
        }
    }

    fn files(project: &ProjectContext<'_>, found: &mut Diagnostics) {
        for file in &project.files {
            let message = format!("one of {}", project.files.len());
            found.push(file, file.ast.root(), message);
        }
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
        let runner = Runner {
            root,
            config: &Config::parse("[tool.seedbed]\nsource = [\".\"]\n").expect("valid"),
            rules,
        };
        let files = files.iter().map(|(path, role)| SourceFile {
            path: (*path).to_owned(),
            role: *role,
        });
        runner.run(files.collect())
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
    fn no_other_rule_reads_a_refused_file() {
        let root = project(
            "refused",
            &[
                ("a.py", b"def f(): pass\n"),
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
                "a.py:1:1: files: one of 1",
                "a.py:1:1: functions: f",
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
        let root = project("deep", &[("deep.py", source.as_bytes())]);
        let report = run(&root, &[("deep.py", Role::Production)], all()).expect("readable");
        let nested = rows(&report)
            .iter()
            .filter(|row| row.ends_with("nesting: control flow nested deeper than 1 in f"))
            .count();
        assert_eq!(nested, 3);
        assert!(!rows(&report).iter().any(|row| row.contains("syntax-error")));
    }
}
