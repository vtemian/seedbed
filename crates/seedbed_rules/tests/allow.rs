#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use seedbed_project::{Config, ProjectError, Role, SourceFile, Tree};
    use seedbed_rules::{
        Check, Diagnostics, FileContext, Origin, ProjectContext, ProjectDiagnostics, Report, Rule,
        Runner,
    };

    const FUNCTIONS: Rule = rule("functions", &[], Check::File(functions));
    const OUTSIDE_TESTS: Rule = rule("outside-tests", &[Role::Test], Check::File(functions));
    const WHOLE: Rule = rule("whole", &[], Check::Project(whole));

    const BAD: Rule = rule("bad", &[], Check::File(bad));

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
            found.push_named(file, function, &name, format!("function {name}"));
        }
    }

    fn bad(file: &FileContext<'_>, found: &mut Diagnostics) {
        for function in file.ast.functions() {
            if file.ast.text(file.ast.range(function)).contains("bad") {
                let name = file.ast.dotted_name(function).unwrap_or_default();
                found.push_named(file, function, &name, format!("bad {name}"));
            }
        }
    }

    fn whole(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        for file in &project.files {
            functions(file, found);
        }
    }

    fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("allow_{name}"));
        fs::create_dir_all(&root).expect("the folder is writable");
        for (path, source) in files {
            fs::write(root.join(path), source).expect("the file is writable");
        }
        root
    }

    fn run(root: &Path, tables: &str, rules: &[&'static Rule], whole: bool) -> Vec<String> {
        let config =
            Config::parse(&format!("[tool.seedbed]\nsource = [\".\"]\n{tables}")).expect("valid");
        let runner = Runner {
            root,
            config: &config,
            rules,
        };
        let mut names: Vec<String> = fs::read_dir(root)
            .expect("readable")
            .map(|entry| entry.expect("readable").file_name())
            .map(|name| name.into_string().expect("UTF-8"))
            .collect();
        names.sort_unstable();
        let files = names.into_iter().map(|path| SourceFile {
            role: if path.starts_with("test_") {
                Role::Test
            } else {
                Role::Production
            },
            path,
        });
        let report = if whole {
            let tree = Tree::new(root, &config).expect("readable");
            runner.run(files.collect(), &tree)
        } else {
            runner.run_part(files.collect())
        };
        rows(&report.expect("readable"))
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

    fn table(rule: &str, entries: &[(&str, &str)]) -> String {
        let mut table = format!("[tool.seedbed.allow.{rule}]\n");
        for (key, reason) in entries {
            let line = format!("\"{key}\" = \"{reason}\"\n");
            table.push_str(&line);
        }
        table
    }

    #[test]
    fn an_allowed_finding_is_dropped() {
        let root = project("dropped", &[("a.py", "def f(): pass\ndef g(): pass\n")]);
        let tables = table("functions", &[("a.py::f", "needed")]);
        assert_eq!(
            run(&root, &tables, &[&FUNCTIONS, &WHOLE], true),
            [
                "a.py:1:1: whole: function f",
                "a.py:2:1: functions: function g",
                "a.py:2:1: whole: function g",
            ]
        );
    }

    #[test]
    fn a_stale_entry_is_a_finding_of_its_rule_at_line_zero() {
        let root = project("stale", &[("b.py", "def g(): pass\n")]);
        let tables = table(
            "functions",
            &[
                ("b.py::f", "x"),
                ("a/gone.py::f", "x"),
                ("src/gone.py::C::m", "x"),
            ],
        );
        assert_eq!(
            run(&root, &tables, &[&FUNCTIONS], true),
            [
                "a/gone.py:0:0: functions: allow entry `a/gone.py::f` matches no finding; delete it",
                "b.py:0:0: functions: allow entry `b.py::f` matches no finding; delete it",
                "b.py:1:1: functions: function g",
                "src/gone.py:0:0: functions: allow entry `src/gone.py::C::m` matches no finding; delete it",
            ]
        );
    }

    #[test]
    fn a_bare_path_beside_named_findings_says_how_to_name_one() {
        let root = project("bare", &[("a.py", "def f(): pass\ndef g(): pass\n")]);
        let tables = table("functions", &[("a.py", "x")]);
        assert_eq!(
            run(&root, &tables, &[&FUNCTIONS], true),
            [
                "a.py:0:0: functions: allow entry `a.py` matches only findings that have a name; write \"a.py::f\"",
                "a.py:1:1: functions: function f",
                "a.py:2:1: functions: function g",
            ]
        );
    }

    #[test]
    fn one_entry_covers_every_definition_that_carries_its_name() {
        let pair = |getter: &str, setter: &str| {
            format!(
                "class C:\n    @property\n    def x(self): return self.{getter}\n    @x.setter\n    def x(self, value): self.{setter} = value\n"
            )
        };
        let tables = table("bad", &[("a.py::C.x", "needed")]);
        let stale = "a.py:0:0: bad: allow entry `a.py::C.x` matches no finding; delete it";
        for (folder, getter, setter, expected) in [
            ("both", "bad", "bad", None),
            ("getter", "bad", "ok", None),
            ("setter", "ok", "bad", None),
            ("neither", "ok", "ok", Some(stale)),
        ] {
            let root = project(
                &format!("shared_{folder}"),
                &[("a.py", &pair(getter, setter))],
            );
            let expected: Vec<&str> = expected.into_iter().collect();
            assert_eq!(run(&root, &tables, &[&BAD], true), expected, "{folder}");
        }
        let root = project("shared_bare", &[("a.py", &pair("bad", "bad"))]);
        assert_eq!(
            run(&root, &table("bad", &[("a.py", "x")]), &[&BAD], true)[0],
            "a.py:0:0: bad: allow entry `a.py` matches only findings that have a name; write \"a.py::C.x\""
        );
    }

    #[test]
    fn a_blank_reason_is_a_finding() {
        let root = project("blank", &[("a.py", "def f(): pass\n")]);
        let tables = table("functions", &[("a.py::f", "  ")]);
        let expected = ["a.py:0:0: functions: allow entry `a.py::f` has no reason"];
        assert_eq!(run(&root, &tables, &[&FUNCTIONS], true), expected);
        assert_eq!(run(&root, &tables, &[&FUNCTIONS], false), expected);
    }

    #[test]
    fn an_entry_for_an_exempt_file_is_stale() {
        let root = project("exempt", &[("test_a.py", "def f(): pass\n")]);
        let tables = table("outside-tests", &[("test_a.py::f", "x")]);
        assert_eq!(
            run(&root, &tables, &[&OUTSIDE_TESTS], true),
            [
                "test_a.py:0:0: outside-tests: allow entry `test_a.py::f` matches no finding; delete it"
            ]
        );
    }

    #[test]
    fn a_partial_run_skips_project_rules_and_stale_entries() {
        let root = project("partial", &[("a.py", "def f(): pass\n")]);
        let tables = table("functions", &[("other.py::f", "x")]);
        assert_eq!(
            run(&root, &tables, &[&FUNCTIONS, &WHOLE], false),
            ["a.py:1:1: functions: function f"]
        );
    }

    #[test]
    fn an_entry_is_not_stale_when_its_rule_could_not_read_the_file() {
        let root = project(
            "unread",
            &[("a.py", "x = = 1\n"), ("b.py", "def g(): pass\n")],
        );
        let tables =
            table("functions", &[("a.py::f", "x")]) + &table("whole", &[("b.py::no", "x")]);
        assert_eq!(
            run(&root, &tables, &[&FUNCTIONS, &WHOLE], true),
            ["b.py:1:1: functions: function g"]
        );
    }

    #[test]
    fn a_table_for_a_rule_that_is_not_run_is_an_error() {
        let root = project("unknown", &[]);
        let config = Config::parse("[tool.seedbed]\nsource = [\".\"]\n[tool.seedbed.allow.nope]\n")
            .expect("valid");
        let runner = Runner {
            root: &root,
            config: &config,
            rules: &[&FUNCTIONS],
        };
        let tree = Tree::new(&root, &config).expect("readable");
        let Err(error) = runner.run(Vec::new(), &tree) else {
            panic!("the table is accepted");
        };
        assert_eq!(
            error,
            ProjectError::UnknownRule {
                rule: "nope".into()
            }
        );
    }
}
