#[cfg(test)]
mod tests {
    use std::ffi::OsString;
    use std::fs;
    use std::io::{self, ErrorKind, Write};
    use std::path::{Path, PathBuf};

    use seedbed_cli::{Session, Status, execute};
    use seedbed_rules::{Check, Diagnostics, FileContext, Origin, ProjectContext, Rule};

    const AWKWARD: &str = "say \"é😀\" \\ tab\there\nnext\r\u{8}\u{c}\u{1}\u{1f}\u{7f}";
    const FUNCTIONS: Rule = rule("functions", Origin::Ruff("F999"), Check::File(functions));
    const WHOLE: Rule = rule("whole", Origin::Pylint("R9999"), Check::Project(whole));
    const QUOTING: Rule = rule("quoting", Origin::House, Check::File(quoting));
    const SECOND_NESTING: Rule = rule("nesting", Origin::House, Check::File(quoting));

    const fn rule(name: &'static str, origin: Origin, check: Check) -> Rule {
        Rule {
            name,
            summary: "a test rule",
            advice: "change it",
            origin,
            exempt_roles: &[],
            check,
        }
    }

    fn functions(file: &FileContext<'_>, found: &mut Diagnostics) {
        for function in file.ast.functions() {
            let name = file.ast.function_name(function).unwrap_or_default();
            found.push_named(file, function, name, format!("function {name}"));
        }
    }

    fn whole(project: &ProjectContext<'_>, found: &mut Diagnostics) {
        for file in &project.files {
            functions(file, found);
        }
    }

    fn quoting(file: &FileContext<'_>, found: &mut Diagnostics) {
        found.push(file, file.ast.root(), AWKWARD.to_owned());
    }

    struct Ran {
        status: Status,
        out: String,
        err: String,
    }

    struct Failing(ErrorKind);

    impl Write for Failing {
        fn write(&mut self, _buffer: &[u8]) -> io::Result<usize> {
            Err(self.0.into())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn project(name: &str, tables: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("library_{name}"));
        if root.exists() {
            fs::remove_dir_all(&root).expect("the folder is removable");
        }
        fs::create_dir_all(&root).expect("writable");
        let config = format!("[tool.seedbed]\nsource = [\".\"]\n{tables}");
        fs::write(root.join("pyproject.toml"), config).expect("writable");
        for (path, text) in files {
            fs::write(root.join(path), text).expect("writable");
        }
        root
    }

    fn words(arguments: &[&str]) -> Vec<OsString> {
        arguments.iter().map(OsString::from).collect()
    }

    fn ran(root: &Path, rules: &[&'static Rule], arguments: &[&str]) -> Ran {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let session = Session {
            arguments: &words(arguments),
            folder: root,
            ci: false,
            out: &mut out,
            err: &mut err,
        };
        let status = execute(session, rules);
        Ran {
            status,
            out: String::from_utf8(out).expect("UTF-8"),
            err: String::from_utf8(err).expect("UTF-8"),
        }
    }

    #[test]
    fn json_escapes_the_message_and_path_and_carries_the_code() {
        let root = project("json", "", &[("é\"\\.py", "def f(): pass\n")]);
        let ran = ran(
            &root,
            &[&QUOTING, &FUNCTIONS],
            &["check", "--format", "json"],
        );
        assert_eq!(ran.status, Status::Findings);
        assert_eq!(
            ran.out,
            concat!(
                r#"{"rule":"functions","path":"é\"\\.py","line":1,"column":1,"message":"function f","code":"F999"}"#,
                "\n",
                r#"{"rule":"quoting","path":"é\"\\.py","line":1,"column":1,"message":"say \"é😀\" \\ tab\there\nnext\r\u0008\u000c\u0001\u001f"#,
                "\u{7f}\"}\n",
            )
        );
    }

    #[test]
    fn a_text_row_stays_on_one_line_and_is_read_back_from_the_baseline() {
        let root = project("text", "", &[("a.py", "x = 1\n")]);
        let shown = ran(&root, &[&QUOTING], &["check"]);
        assert_eq!(shown.out.lines().count(), 1, "{}", shown.out);
        assert_eq!(ran(&root, &[&QUOTING], &["baseline"]).status, Status::Clean);
        assert_eq!(ran(&root, &[&QUOTING], &["check"]).status, Status::Clean);
    }

    #[test]
    fn a_projects_own_rules_are_listed_and_explained_by_code() {
        let root = project("own", "", &[]);
        let listed = ran(&root, &[&FUNCTIONS, &WHOLE], &["list"]);
        assert!(
            listed
                .out
                .contains("functions     ruff F999     a test rule\n")
        );
        assert!(
            listed
                .out
                .contains("whole         pylint R9999  a test rule\n")
        );
        let explained = ran(&root, &[&FUNCTIONS, &WHOLE], &["explain", "R9999"]);
        assert!(explained.out.starts_with("whole\norigin: pylint R9999\n"));
        let twice = ran(&root, &[&SECOND_NESTING], &["list"]);
        assert_eq!(twice.status, Status::Failed);
        assert_eq!(
            twice.err,
            "seedbed: two rules are registered as `nesting`\n"
        );
    }

    #[test]
    fn allow_tables_apply_before_the_baseline() {
        let tables = "[tool.seedbed.allow.functions]\n\"a.py::f\" = \"needed\"\n";
        let root = project(
            "allow",
            tables,
            &[("a.py", "def f(): pass\ndef g(): pass\n")],
        );
        let found = ran(&root, &[&FUNCTIONS], &["check"]);
        assert_eq!(found.out, "a.py:2:1: functions: function g\n");
        assert_eq!(
            ran(&root, &[&FUNCTIONS], &["baseline"]).status,
            Status::Clean
        );
        let baseline = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert!(!baseline.contains("function f"), "{baseline}");
    }

    #[test]
    fn a_fault_in_an_allow_table_is_never_recorded() {
        let tables = "[tool.seedbed.allow.functions]\n\"a.py::gone\" = \"x\"\n\"a.py::f\" = \"\"\n";
        let root = project("fault", tables, &[("a.py", "def f(): pass\n")]);
        let recorded = ran(&root, &[&FUNCTIONS], &["baseline", "--force"]);
        assert_eq!(recorded.status, Status::Findings);
        assert!(recorded.err.contains("pyproject.toml"), "{}", recorded.err);
        let checked = ran(&root, &[&FUNCTIONS], &["check"]);
        assert_eq!(checked.status, Status::Findings);
        assert_eq!(
            checked.out,
            "a.py:0:0: functions: allow entry `a.py::f` has no reason\n\
             a.py:0:0: functions: allow entry `a.py::gone` matches no finding; delete it\n"
        );
        let part = ran(&root, &[&FUNCTIONS], &["check", "a.py"]);
        assert_eq!(
            part.out,
            "a.py:0:0: functions: allow entry `a.py::f` has no reason\n"
        );
        assert!(!part.err.contains("change it"), "{}", part.err);
        let covering = ran(&root, &[&FUNCTIONS], &["check", "."]);
        assert_eq!(covering.out, checked.out);
        fs::write(root.join("b.py"), "def g(): pass\n").expect("writable");
        let mixed = ran(&root, &[&FUNCTIONS], &["check"]);
        assert!(
            mixed
                .err
                .contains("functions: 1 new (0 in the baseline): change it\n"),
            "{}",
            mixed.err
        );
    }

    #[test]
    fn explicit_paths_keep_the_counts_of_project_rules() {
        let root = project("whole", "", &[("a.py", "def f(): pass\n")]);
        assert_eq!(ran(&root, &[&WHOLE], &["baseline"]).status, Status::Clean);
        let before = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        let part = ran(&root, &[&WHOLE], &["check", "a.py"]);
        assert_eq!(part.status, Status::Clean);
        assert!(part.err.contains("project rules"));
        let after = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert_eq!(before, after);
    }

    #[test]
    fn only_a_closed_pipe_is_ignored_when_writing() {
        let root = project("writing", "", &[]);
        for (kind, expected) in [
            (ErrorKind::BrokenPipe, Status::Clean),
            (ErrorKind::StorageFull, Status::Failed),
        ] {
            let session = Session {
                arguments: &words(&["list"]),
                folder: &root,
                ci: false,
                out: &mut Failing(kind),
                err: &mut Vec::new(),
            };
            assert_eq!(execute(session, &[]), expected);
        }
    }

    #[test]
    fn forcing_takes_the_found_counts_of_a_project_rule_when_a_file_is_refused() {
        let root = project(
            "forced_refused",
            "",
            &[
                ("a.py", "def f(): pass\n"),
                ("b.py", "def g(): pass\n"),
                ("c.py", "def h(): pass\n"),
            ],
        );
        assert_eq!(ran(&root, &[&WHOLE], &["baseline"]).status, Status::Clean);
        fs::write(root.join("a.py"), "def f(): pass\ndef f(): pass\n").expect("writable");
        fs::write(root.join("c.py"), "x = = 1\n").expect("writable");
        ran(&root, &[&WHOLE], &["baseline", "--force"]);
        let baseline = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert!(baseline.contains("\"a.py::function f\": 2"), "{baseline}");
        assert!(baseline.contains("\"b.py::function g\": 1"), "{baseline}");
        assert!(baseline.contains("\"c.py::function h\": 1"), "{baseline}");
    }
}
