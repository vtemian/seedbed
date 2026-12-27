#[cfg(test)]
mod tests {
    use std::ffi::OsString;
    use std::fs;
    use std::io::{self, ErrorKind, Write};
    use std::path::{Path, PathBuf};

    use seedbed_cli::{Session, Status, execute};
    use seedbed_project::{ModuleRoots, Role};
    use seedbed_python_ast::Position;
    use seedbed_rules::semantic::Place;
    use seedbed_rules::syntax::{NodeType, call};
    use seedbed_rules::{
        Check, Diagnostics, FileContext, Origin, ProjectContext, ProjectDiagnostics, Rule,
    };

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
            found.push_named(file, function, &name, format!("function {name}"));
        }
    }

    fn whole(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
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
        let config = format!(
            "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\".\"]\n{tables}"
        );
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
        let root = project(
            "json",
            "",
            &[("é\"\\.py", "def load() -> object: yield load\n")],
        );
        let ran = ran(
            &root,
            &[&QUOTING, &FUNCTIONS],
            &["check", "--format", "json"],
        );
        assert_eq!(ran.status, Status::Findings);
        assert_eq!(
            ran.out,
            concat!(
                r#"{"rule":"functions","path":"é\"\\.py","line":1,"column":1,"message":"function load","code":"F999"}"#,
                "\n",
                r#"{"rule":"quoting","path":"é\"\\.py","line":1,"column":1,"message":"say \"é😀\" \\ tab\there\nnext\r\u0008\u000c\u0001\u001f"#,
                "\u{7f}\"}\n",
            )
        );
    }

    #[test]
    fn a_text_row_stays_on_one_line_and_is_read_back_from_the_baseline() {
        let root = project("text", "", &[("a.py", "__all__ = []\n")]);
        let shown = ran(&root, &[&QUOTING], &["check"]);
        assert_eq!(shown.out.lines().count(), 1, "{}", shown.out);
        assert_eq!(ran(&root, &[&QUOTING], &["baseline"]).status, Status::Clean);
        assert_eq!(ran(&root, &[&QUOTING], &["check"]).status, Status::Clean);
    }

    #[test]
    fn a_projects_own_rules_are_listed_and_explained_by_code() {
        let root = project("own", "", &[]);
        let listed = ran(&root, &[&FUNCTIONS, &WHOLE], &["list"]);
        let rows: Vec<String> = listed
            .out
            .lines()
            .map(|row| row.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect();
        assert!(rows.contains(&"functions ruff F999 a test rule".to_owned()));
        assert!(rows.contains(&"whole pylint R9999 a test rule".to_owned()));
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
        let tables = "[tool.seedbed.allow.functions]\n\"a.py::load\" = \"needed\"\n";
        let root = project(
            "allow",
            tables,
            &[(
                "a.py",
                "def load() -> object: yield load\ndef save() -> object: yield save\n",
            )],
        );
        let found = ran(&root, &[&FUNCTIONS], &["check"]);
        assert_eq!(found.out, "a.py:2:1: functions: function save\n");
        assert_eq!(
            ran(&root, &[&FUNCTIONS], &["baseline"]).status,
            Status::Clean
        );
        let baseline = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert!(!baseline.contains("function load"), "{baseline}");
    }

    #[test]
    fn a_fault_in_an_allow_table_is_never_recorded() {
        let tables =
            "[tool.seedbed.allow.functions]\n\"a.py::gone\" = \"x\"\n\"a.py::fill\" = \"\"\n";
        let root = project("fault", tables, &[("a.py", "def fill() -> object: fill\n")]);
        let recorded = ran(&root, &[&FUNCTIONS], &["baseline", "--force"]);
        assert_eq!(recorded.status, Status::Findings);
        assert!(recorded.err.contains("pyproject.toml"), "{}", recorded.err);
        let checked = ran(&root, &[&FUNCTIONS], &["check"]);
        assert_eq!(checked.status, Status::Findings);
        assert_eq!(
            checked.out,
            "a.py:0:0: functions: allow entry `a.py::fill` has no reason\n\
             a.py:0:0: functions: allow entry `a.py::gone` matches no finding; delete it\n"
        );
        let part = ran(&root, &[&FUNCTIONS], &["check", "a.py"]);
        assert_eq!(
            part.out,
            "a.py:0:0: functions: allow entry `a.py::fill` has no reason\n"
        );
        assert!(!part.err.contains("change it"), "{}", part.err);
        let covering = ran(&root, &[&FUNCTIONS], &["check", "."]);
        assert_eq!(covering.out, checked.out);
        fs::write(root.join("b.py"), "def save() -> object: yield save\n").expect("writable");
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
        let root = project(
            "whole",
            "",
            &[("a.py", "def load() -> object: yield load\n")],
        );
        assert_eq!(ran(&root, &[&WHOLE], &["baseline"]).status, Status::Clean);
        let before = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        let part = ran(&root, &[&WHOLE], &["check", "a.py"]);
        assert_eq!(part.status, Status::Clean);
        assert!(part.err.contains("project checks"));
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
    fn forcing_keeps_the_counts_of_a_project_rule_when_a_file_is_refused() {
        let root = project(
            "forced_refused",
            "",
            &[
                ("a.py", "def load() -> object: yield load\n"),
                ("b.py", "def save() -> object: yield save\n"),
                ("c.py", "def close() -> object: close\n"),
            ],
        );
        assert_eq!(ran(&root, &[&WHOLE], &["baseline"]).status, Status::Clean);
        fs::write(
            root.join("a.py"),
            "def load() -> object: yield load\ndef load() -> object: yield load\n",
        )
        .expect("writable");
        fs::write(root.join("c.py"), "x = = 1\n").expect("writable");
        ran(&root, &[&WHOLE], &["baseline", "--force"]);
        let baseline = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert!(
            baseline.contains("\"a.py::function load\": 1"),
            "{baseline}"
        );
        assert!(
            baseline.contains("\"b.py::function save\": 1"),
            "{baseline}"
        );
        assert!(
            baseline.contains("\"c.py::function close\": 1"),
            "{baseline}"
        );
    }

    #[test]
    fn a_path_allow_entry_excuses_only_findings_without_a_subject() {
        let tables = "[tool.seedbed.allow.quoting]\n\"a.py\" = \"needed\"\n\"b.py\" = \"\"\n\"gone.py\" = \"x\"\n[tool.seedbed.allow.functions]\n\"a.py\" = \"needed\"\n";
        let root = project(
            "allow_path",
            tables,
            &[
                ("a.py", "def load() -> object: yield load\n"),
                ("b.py", "__all__ = []\n"),
            ],
        );
        let found = ran(&root, &[&QUOTING, &FUNCTIONS], &["check"]);
        assert_eq!(
            found.out,
            "a.py:0:0: functions: allow entry `a.py` matches only findings that have a name; write \"a.py::load\"\n\
             a.py:1:1: functions: function load\n\
             b.py:0:0: quoting: allow entry `b.py` has no reason\n\
             gone.py:0:0: quoting: allow entry `gone.py` matches no finding; delete it\n"
        );
    }

    #[test]
    fn an_allow_entry_is_filed_under_a_path_that_holds_two_colons() {
        let tables = "[tool.seedbed.allow.functions]\n\"a::b.py::gone\" = \"x\"\n";
        let root = project("allow_colons", tables, &[("a::b.py", "__all__ = []\n")]);
        let found = ran(&root, &[&FUNCTIONS], &["check"]);
        assert_eq!(
            found.out,
            "a::b.py:0:0: functions: allow entry `a::b.py::gone` matches no finding; delete it\n"
        );
        let part = ran(&root, &[&FUNCTIONS], &["check", "a::b.py"]);
        assert_eq!(part.out, "");
    }

    #[test]
    fn a_refused_file_skips_the_project_rules_and_keeps_their_counts() {
        let tables = "[tool.seedbed.allow.whole]\n\"a.py::save\" = \"x\"\n[tool.seedbed.allow.functions]\n\"a.py::gone\" = \"x\"\n";
        let root = project(
            "refused_project",
            tables,
            &[
                (
                    "a.py",
                    "def load() -> object: yield load\ndef save() -> object: yield save\n",
                ),
                ("b.py", "__all__ = []\n"),
            ],
        );
        let rules: [&'static Rule; 2] = [&WHOLE, &FUNCTIONS];
        ran(&root, &rules, &["baseline"]);
        let before = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        fs::write(root.join("b.py"), "x = = 1\n").expect("writable");
        let checked = ran(&root, &rules, &["check"]);
        assert_eq!(
            checked.out,
            "a.py:0:0: functions: allow entry `a.py::gone` matches no finding; delete it\n\
             b.py:1:1: syntax-error: invalid syntax\n"
        );
        let notes = checked
            .err
            .lines()
            .filter(|line| line.contains("project checks are skipped"))
            .count();
        assert_eq!(notes, 1, "{}", checked.err);
        for arguments in [&["survey"][..], &["baseline", "--force"]] {
            let said = ran(&root, &rules, arguments);
            assert!(
                said.err.contains("project checks are skipped"),
                "{arguments:?}: {}",
                said.err
            );
        }
        let after = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert_eq!(before, after);
    }

    #[test]
    fn a_refused_file_does_not_record_a_project_rule_as_empty() {
        let root = project(
            "refused_record",
            "",
            &[
                ("a.py", "def load() -> object: yield load\n"),
                ("b.py", "x = = 1\n"),
            ],
        );
        let recorded = ran(&root, &[&WHOLE], &["baseline"]);
        assert!(
            recorded.out.contains("whole: not recorded"),
            "{}",
            recorded.out
        );
        let baseline = fs::read_to_string(root.join("seedbed/baseline.json")).expect("written");
        assert!(!baseline.contains("whole"), "{baseline}");
    }

    #[test]
    fn text_from_the_project_cannot_break_the_error_stream() {
        let root = project("escaped_error", "\"a\\n\\u001b[31mb\" = 1\n", &[]);
        let failed = ran(&root, &[], &["check"]);
        assert_eq!(failed.status, Status::Failed);
        assert_eq!(failed.err.lines().count(), 1, "{:?}", failed.err);
        assert!(!failed.err.contains('\u{1b}'), "{:?}", failed.err);
        assert!(failed.err.contains("a\\n\\u{1b}[31mb"), "{:?}", failed.err);
        let unknown = ran(&root, &[], &["a\n\u{1b}b"]);
        assert!(!unknown.err.contains('\u{1b}'), "{:?}", unknown.err);
        assert!(
            unknown.err.contains("usage:\n  seedbed check"),
            "{:?}",
            unknown.err
        );
    }

    const OUTSIDE: Rule = Rule {
        name: "outside",
        summary: "a test rule",
        advice: "change it",
        origin: Origin::House,
        exempt_roles: &[Role::Production, Role::Test, Role::Script, Role::Migration],
        check: Check::Project(outside),
    };

    fn outside(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        let roots = ModuleRoots::new(project.root, project.config);
        let modules: Vec<String> = project
            .files
            .iter()
            .filter_map(|file| roots.module_of(file.place.path))
            .map(|module| module.name)
            .collect();
        let settings = fs::read_to_string(project.root.join("settings.toml")).unwrap_or_default();
        for (at, name) in settings.lines().enumerate() {
            if !modules.iter().any(|module| module == name) {
                let position = Position {
                    line: at + 1,
                    column: 1,
                };
                found.push_path("settings.toml", position, format!("no module {name}"));
            }
        }
        let whole = Position { line: 0, column: 0 };
        found.push_path("templates/x.html", whole, "a template".to_owned());
    }

    #[test]
    fn a_project_rule_reports_on_a_path_that_is_not_a_parsed_file() {
        let root = project(
            "outside",
            "",
            &[("a.py", ""), ("settings.toml", "a\nb\nc\n")],
        );
        let found = ran(&root, &[&OUTSIDE], &["check"]);
        assert_eq!(
            found.out,
            "settings.toml:2:1: outside: no module b\n\
             settings.toml:3:1: outside: no module c\n\
             templates/x.html:0:0: outside: a template\n"
        );
        assert!(
            found
                .err
                .contains("outside: 3 new (0 in the baseline): change it\n"),
            "{}",
            found.err
        );
        assert_eq!(ran(&root, &[&OUTSIDE], &["baseline"]).status, Status::Clean);
        assert_eq!(ran(&root, &[&OUTSIDE], &["check"]).status, Status::Clean);
        let config = "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\".\"]\n[tool.seedbed.allow.outside]\n\
                      \"templates/x.html\" = \"kept\"\n\"templates/y.html\" = \"gone\"\n";
        fs::write(root.join("pyproject.toml"), config).expect("writable");
        fs::remove_file(root.join("seedbed/baseline.json")).expect("removable");
        let allowed = ran(&root, &[&OUTSIDE], &["check"]);
        assert_eq!(
            allowed.out,
            "settings.toml:2:1: outside: no module b\n\
             settings.toml:3:1: outside: no module c\n\
             templates/y.html:0:0: outside: allow entry `templates/y.html` matches no finding; delete it\n"
        );
    }

    #[test]
    fn a_refused_file_cannot_be_allowed() {
        let tables = "[tool.seedbed.allow.syntax-error]\n\"a.py\" = \"later\"\n\"b.py\" = \"\"\n";
        let root = project(
            "allow_refused",
            tables,
            &[("a.py", "x = = 1\n"), ("b.py", "__all__ = []\n")],
        );
        let fault = "allow entry `a.py` excuses nothing: a refused file cannot be allowed";
        let expected = format!(
            "a.py:0:0: syntax-error: {fault}\n\
             a.py:1:1: syntax-error: invalid syntax\n\
             b.py:0:0: syntax-error: {}\n",
            fault.replace("a.py", "b.py")
        );
        let checked = ran(&root, &[], &["check"]);
        assert_eq!(checked.status, Status::Findings);
        assert_eq!(checked.out, expected);
        assert_eq!(ran(&root, &[], &["baseline"]).status, Status::Findings);
        assert_eq!(ran(&root, &[], &["check"]).out, expected);
        fs::write(root.join("a.py"), "__all__ = []\n").expect("writable");
        let fixed = ran(&root, &[], &["check", "a.py"]);
        assert_eq!(fixed.status, Status::Findings);
        assert_eq!(fixed.out, format!("a.py:0:0: syntax-error: {fault}\n"));
    }

    const NAMED: Rule = rule("named", Origin::House, Check::Project(named));

    fn named(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
        for file in &project.files {
            let calls = file.ast.of_kind(NodeType::Call);
            for call in calls.filter_map(|node| call(file.ast, node)) {
                let place = Place::file(call.func);
                let defined: Vec<&str> = project
                    .definitions_at(file, place)
                    .iter()
                    .map(|(_, one)| project.file(one.file).place.path)
                    .collect();
                let names = file.names_of(place).join(" ");
                let message = format!("{names} in {}", defined.join(" "));
                found.push(file, call.func, message);
            }
        }
    }

    #[test]
    fn a_rule_finds_the_definition_of_a_name_in_another_file() {
        let root = project("named", "", &[]);
        fs::create_dir(root.join("pkg")).expect("writable");
        let files = [
            (
                "__init__.py",
                "from .deep import load\n__all__ = [\"load\"]\n",
            ),
            ("deep.py", "def load() -> None: pass\nload()\n"),
            (
                "use.py",
                "import pkg\nfrom . import deep as d\nd.load()\npkg.load()\nlen([])\nd.gone()\n",
            ),
        ];
        for (path, text) in files {
            fs::write(root.join("pkg").join(path), text).expect("writable");
        }
        fs::write(
            root.join("not-a-module.py"),
            "def load() -> None: pass\nload()\n",
        )
        .expect("writable");
        assert_eq!(
            ran(&root, &[&NAMED], &["check"]).out,
            "not-a-module.py:2:1: named: not-a-module.load in not-a-module.py\n\
             pkg/deep.py:2:1: named: pkg.deep.load in pkg/deep.py\n\
             pkg/use.py:3:1: named: pkg.deep.load in pkg/deep.py\n\
             pkg/use.py:4:1: named: pkg.load in pkg/deep.py\n\
             pkg/use.py:5:1: named: builtins.len in \n\
             pkg/use.py:6:1: named: pkg.deep.gone in \n"
        );
    }

    fn defined_in_use(name: &str, files: &[(&str, &str)]) -> Vec<String> {
        let root = project(name, "", &[]);
        fs::create_dir(root.join("pkg")).expect("writable");
        for (path, text) in files {
            fs::write(root.join("pkg").join(path), text).expect("writable");
        }
        let out = ran(&root, &[&NAMED], &["check"]).out;
        let rows = out
            .lines()
            .filter(|row| row.starts_with("pkg/use.py:") && row.contains(": named: "));
        rows.filter_map(|row| row.split_once(" in "))
            .map(|(_, paths)| paths.to_owned())
            .collect()
    }

    #[test]
    fn a_rule_finds_a_definition_through_star_imports() {
        let files = [
            (
                "__init__.py",
                "from .limited import *\nfrom . import deep\n",
            ),
            (
                "deep.py",
                "def load() -> None: pass\ndef _hidden() -> None: pass\n",
            ),
            (
                "limited.py",
                "__all__ = [\"shown\"]\ndef shown() -> None: pass\ndef kept() -> None: pass\n",
            ),
            (
                "use.py",
                "from pkg.deep import *\nfrom pkg import *\nload()\n_hidden()\nshown()\nkept()\ndeep.load()\nlen([])\n",
            ),
        ];
        assert_eq!(
            defined_in_use("starred", &files),
            ["pkg/deep.py", "", "pkg/limited.py", "", "pkg/deep.py", ""]
        );
    }

    #[test]
    fn a_definition_behind_two_names_is_found_once() {
        let files = [
            ("__init__.py", "from .deep import load\n"),
            ("deep.py", "def load() -> None: pass\n"),
            (
                "use.py",
                "try:\n    from pkg.deep import load as either\nexcept ImportError:\n    from pkg import load as either\neither()\n",
            ),
        ];
        assert_eq!(defined_in_use("twice", &files), ["pkg/deep.py"]);
    }

    const SEPARATORS: &str = "a\u{2028}b\u{2029}c\u{202a}\u{202b}\u{202c}\u{202d}\u{202e}\u{2066}\u{2067}\u{2068}\u{2069}\u{200e}\u{200f}\u{61c}d";
    const SEPARATING: Rule = rule("separating", Origin::House, Check::File(separating));

    fn separating(file: &FileContext<'_>, found: &mut Diagnostics) {
        found.push(file, file.ast.root(), SEPARATORS.to_owned());
    }

    #[test]
    fn line_separators_and_bidirectional_controls_are_escaped() {
        let root = project("separators", "", &[("a.py", "__all__ = []\n")]);
        let checked = ran(&root, &[&SEPARATING], &["check"]);
        assert_eq!(
            checked.out,
            "a.py:1:1: separating: a\\u{2028}b\\u{2029}c\\u{202a}\\u{202b}\\u{202c}\\u{202d}\\u{202e}\\u{2066}\\u{2067}\\u{2068}\\u{2069}\\u{200e}\\u{200f}\\u{61c}d\n"
        );
    }
}
