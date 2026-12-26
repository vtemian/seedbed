#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output, Stdio};

    use seedbed_rules::{Origin, all};

    const ONE: &str = "def load(rows: list[int]) -> object:\n    for row in rows:\n        if row:\n            yield row\n\n\n__all__ = [\"load\"]\n";
    const ROW: &str = "a.py:3:9: nesting: control flow nested deeper than 1 in load";
    const CONFIG: &str =
        "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\"apps\"]\n";

    fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("commands_{name}"));
        if root.exists() {
            fs::remove_dir_all(&root).expect("the folder is removable");
        }
        for (path, text) in files {
            let path = root.join(path);
            fs::create_dir_all(path.parent().expect("a file has a folder")).expect("writable");
            fs::write(path, text).expect("writable");
        }
        fs::create_dir_all(&root).expect("writable");
        root
    }

    fn apps(name: &str) -> PathBuf {
        project(
            name,
            &[
                ("pyproject.toml", CONFIG),
                ("apps/a.py", ONE),
                ("apps/web/b.py", ONE),
                ("docs/c.py", ONE),
            ],
        )
    }

    fn command(folder: &Path, arguments: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_seedbed"));
        command.args(arguments).current_dir(folder).env_remove("CI");
        command
    }

    fn seedbed(folder: &Path, arguments: &[&str]) -> Output {
        command(folder, arguments)
            .output()
            .expect("the binary runs")
    }

    fn out(output: &Output) -> Vec<String> {
        let text = String::from_utf8(output.stdout.clone()).expect("UTF-8");
        text.lines().map(str::to_owned).collect()
    }

    fn err(output: &Output) -> String {
        String::from_utf8(output.stderr.clone()).expect("UTF-8")
    }

    fn refused(folder: &Path, arguments: &[&str], message: &str) {
        let output = seedbed(folder, arguments);
        assert_eq!(output.status.code(), Some(2), "{arguments:?}");
        assert!(out(&output).is_empty(), "{arguments:?}");
        assert!(
            err(&output).contains(message),
            "{arguments:?}: {}",
            err(&output)
        );
    }

    fn row(path: &str) -> String {
        ROW.replace("a.py", path)
    }

    fn counted(name: &str, counts: &str) -> String {
        let width = all()
            .iter()
            .map(|rule| rule.name.len())
            .max()
            .unwrap_or_default();
        format!("{name:width$}  {counts}")
    }

    fn survey() -> Vec<String> {
        let mut quiet: Vec<&str> = all()
            .iter()
            .map(|rule| rule.name)
            .filter(|name| *name != "nesting")
            .collect();
        quiet.sort_unstable();
        let mut rows: Vec<String> = quiet
            .iter()
            .map(|name| counted(name, "0 findings in 0 files"))
            .collect();
        rows.push(counted("nesting", "2 findings in 2 files"));
        rows
    }

    #[test]
    fn list_names_every_rule_with_origin_and_summary() {
        let output = seedbed(&project("list", &[]), &["list"]);
        assert_eq!(output.status.code(), Some(0));
        let rows = out(&output);
        assert_eq!(rows.len(), all().len());
        for rule in all() {
            let named = format!("{} ", rule.name);
            let row = rows.iter().find(|row| row.starts_with(&named));
            let origin = match rule.origin {
                Origin::House => " house ".to_owned(),
                Origin::Ruff(code) => format!(" ruff {code} "),
                Origin::Pylint(code) => format!(" pylint {code} "),
            };
            assert!(
                row.is_some_and(|row| row.contains(&origin) && row.ends_with(rule.summary)),
                "{named}: {rows:?}"
            );
        }
    }

    #[test]
    fn explain_gives_origin_summary_and_advice() {
        let folder = project("explain", &[]);
        let output = seedbed(&folder, &["explain", "nesting"]);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(
            out(&output),
            [
                "nesting",
                "origin: house",
                "summary: control flow nested more than one level inside a function",
                "advice: flatten with early returns, continue or helpers",
            ]
        );
        refused(&folder, &["explain", "nope"], "no rule is named `nope`");
        refused(&folder, &["explain"], "explain takes one rule");
        refused(&folder, &["explain", "a", "b"], "explain takes one rule");
    }

    #[test]
    fn explain_finds_a_ruff_rule_by_code_and_by_name() {
        let folder = project("explain-ruff", &[]);
        for wanted in ["F632", "is-literal"] {
            let output = seedbed(&folder, &["explain", wanted]);
            assert_eq!(output.status.code(), Some(0), "{wanted}");
            let rows = out(&output);
            assert_eq!(rows[..2], ["is-literal", "origin: ruff F632"], "{wanted}");
        }
    }

    #[test]
    fn help_is_printed_to_the_output() {
        let folder = project("help", &[]);
        for arguments in [&["--help"][..], &["check", "--help"], &["-h"]] {
            let output = seedbed(&folder, arguments);
            assert_eq!(output.status.code(), Some(0));
            assert!(
                out(&output)
                    .iter()
                    .any(|line| line.contains("seedbed check"))
            );
        }
    }

    #[test]
    fn unknown_commands_and_flags_are_refused() {
        let folder = apps("unknown");
        refused(&folder, &[], "seedbed check");
        refused(&folder, &["lint"], "no command `lint`");
        refused(&folder, &["check", "--fix"], "no flag `--fix`");
        refused(&folder, &["check", "--rows"], "`check` takes no `--rows`");
        refused(&folder, &["check", "--force"], "`check` takes no `--force`");
        refused(
            &folder,
            &["list", "--format", "json"],
            "`list` takes no `--format`",
        );
        refused(&folder, &["list", "apps"], "`list` takes no path");
        refused(&folder, &["survey", "apps"], "`survey` takes no path");
        refused(&folder, &["baseline", "apps"], "`baseline` takes no path");
        refused(
            &folder,
            &["check", "--format"],
            "`--format` takes `text` or `json`",
        );
        refused(
            &folder,
            &["check", "--format", "xml"],
            "`--format` takes `text` or `json`",
        );
    }

    #[test]
    fn a_missing_project_or_a_bad_config_is_refused() {
        let folder = project(
            "no_table",
            &[("pyproject.toml", "[project]\nname = \"x\"\n")],
        );
        refused(&folder, &["check"], "no [tool.seedbed] table");
        let root = Path::new("/");
        refused(root, &["check"], "no pyproject.toml");
        let folder = project(
            "unknown_table",
            &[
                (
                    "pyproject.toml",
                    "[tool.seedbed]\nsource = [\"apps\"]\n[tool.seedbed.allow.nope]\n",
                ),
                ("apps/a.py", ""),
            ],
        );
        refused(&folder, &["check"], "no rule is named `nope`");
    }

    #[test]
    fn check_reads_the_project_of_the_nearest_folder_above() {
        let folder = apps("upward");
        let output = seedbed(&folder.join("apps/web"), &["check"]);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(out(&output), [row("apps/a.py"), row("apps/web/b.py")]);
        assert!(!err(&output).contains("skipped"));
    }

    #[test]
    fn explicit_paths_are_relative_to_the_folder_and_read_once() {
        let folder = apps("explicit");
        let web = folder.join("apps/web");
        let output = seedbed(&web, &["check", "b.py", ".", "b.py", "../web/b.py"]);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(out(&output), [row("apps/web/b.py")]);
        assert!(err(&output).contains("skipped"));
        let absolute = folder.join("apps/a.py");
        let output = seedbed(&web, &["check", absolute.to_str().expect("UTF-8")]);
        assert_eq!(out(&output), [row("apps/a.py")]);
    }

    fn skipped(folder: &Path, arguments: &[&str], line: &str) {
        let output = seedbed(folder, arguments);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{arguments:?}: {}",
            err(&output)
        );
        assert!(out(&output).is_empty(), "{arguments:?}");
        assert!(
            err(&output).lines().any(|found| found == line),
            "{arguments:?}: {}",
            err(&output)
        );
    }

    #[test]
    fn a_path_that_is_not_a_project_file_is_skipped_with_its_reason() {
        let folder = project(
            "skips",
            &[
                (
                    "pyproject.toml",
                    "[tool.seedbed]\nsource = [\"apps\"]\nexclude = [\"apps/vendor\"]\n",
                ),
                ("apps/a.py", ONE),
                ("apps/notes.txt", "x\n"),
                ("apps/vendor/v.py", ONE),
                ("apps/.hidden/h.py", ONE),
                ("setup.py", ONE),
                ("docs/c.py", ONE),
            ],
        );
        for (path, reason) in [
            ("setup.py", "outside the source, tests and scripts roots"),
            ("docs", "outside the source, tests and scripts roots"),
            ("apps/vendor/v.py", "excluded"),
            ("apps/vendor", "excluded"),
            ("apps/notes.txt", "not a Python file"),
            ("apps/.hidden/h.py", "not a file of this project"),
        ] {
            let line = format!("seedbed: skipped `{path}`: {reason}");
            skipped(&folder, &["check", path], &line);
        }
        let output = seedbed(&folder, &["check", ".."]);
        assert_eq!(output.status.code(), Some(0), "{}", err(&output));
        assert!(err(&output).contains("skipped `..`: outside the project at "));
        let output = seedbed(&folder, &["check", "setup.py", "apps/a.py"]);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(out(&output), [row("apps/a.py")]);
        assert!(err(&output).contains("skipped `setup.py`"));
        refused(&folder, &["check", "nope.py"], "`nope.py`");
        refused(&folder, &["check", "apps", "nope.py"], "`nope.py`");
    }

    #[test]
    fn paths_that_cover_every_root_are_a_full_run() {
        let folder = project(
            "covering",
            &[
                (
                    "pyproject.toml",
                    "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\"src/app\"]\ntests = [\"tests\"]\n",
                ),
                ("src/app/a.py", ONE),
                ("tests/t.py", ONE),
            ],
        );
        for arguments in [
            &["check", "."][..],
            &["check", "src", "tests"],
            &["check", "tests", "src/app"],
        ] {
            let output = seedbed(&folder, arguments);
            assert_eq!(out(&output), [row("src/app/a.py"), row("tests/t.py")]);
            assert!(
                !err(&output).contains("only the named paths"),
                "{arguments:?}"
            );
        }
        let output = seedbed(&folder, &["check", "src"]);
        assert_eq!(out(&output), [row("src/app/a.py")]);
        assert!(err(&output).contains("only the named paths"));
    }

    #[test]
    fn the_format_can_be_joined_to_its_flag() {
        let folder = apps("joined");
        let output = seedbed(&folder, &["check", "--format=json"]);
        assert_eq!(output.status.code(), Some(1), "{}", err(&output));
        assert!(out(&output)[0].starts_with("{\"rule\":\"nesting\""));
        let output = seedbed(&folder, &["check", "--format=text"]);
        assert_eq!(out(&output)[0], row("apps/a.py"));
        refused(
            &folder,
            &["check", "--format=xml"],
            "`--format` takes `text` or `json`",
        );
    }

    #[test]
    fn survey_counts_every_rule_and_ignores_the_baseline() {
        let folder = apps("survey");
        assert_eq!(seedbed(&folder, &["baseline"]).status.code(), Some(0));
        let output = seedbed(&folder, &["survey"]);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(out(&output), survey());
        let output = seedbed(&folder, &["survey", "--rows"]);
        let mut listed = survey();
        listed.push(format!("    {}", row("apps/a.py")));
        listed.push(format!("    {}", row("apps/web/b.py")));
        assert_eq!(out(&output), listed);
    }

    #[test]
    fn json_is_one_object_per_finding() {
        let folder = apps("json");
        let expected = [
            "{\"rule\":\"nesting\",\"path\":\"apps/a.py\",\"line\":3,\"column\":9,\"message\":\"control flow nested deeper than 1 in load\"}",
            "{\"rule\":\"nesting\",\"path\":\"apps/web/b.py\",\"line\":3,\"column\":9,\"message\":\"control flow nested deeper than 1 in load\"}",
        ];
        for arguments in [
            ["check", "--format", "json"],
            ["survey", "--format", "json"],
        ] {
            let output = seedbed(&folder, &arguments);
            assert_eq!(out(&output), expected, "{arguments:?}");
        }
    }

    fn timed(folder: &Path, arguments: &[&str]) -> Vec<(String, u64, String)> {
        err(&seedbed(folder, arguments))
            .lines()
            .filter_map(|line| line.strip_prefix("timings: "))
            .map(|line| {
                let mut words = line.splitn(4, ' ').filter(|word| !word.is_empty());
                let stage = words.next().expect("a stage").to_owned();
                let spent = words.next().expect("a number").parse().expect("integer");
                assert_eq!(words.next(), Some("us"), "{line}");
                (stage, spent, words.next().expect("a label").to_owned())
            })
            .collect()
    }

    #[test]
    fn timings_split_the_run_by_stage_on_the_error_stream() {
        let folder = apps("timings");
        let plain = seedbed(&folder, &["check"]);
        assert!(!err(&plain).contains("timings"));
        let output = seedbed(&folder, &["check", "--timings"]);
        assert_eq!(output.status.code(), plain.status.code());
        assert_eq!(output.stdout, plain.stdout);
        let rows = timed(&folder, &["check", "--timings"]);
        let stages: Vec<&str> = rows.iter().map(|(stage, _, _)| stage.as_str()).collect();
        assert_eq!(
            stages,
            [
                "discover", "read", "parse", "analyse", "index", "rules", "total"
            ]
        );
        let labels: Vec<&str> = rows.iter().map(|(_, _, label)| label.as_str()).collect();
        assert_eq!((labels[0], labels[6]), ("wall", "wall"));
        for label in &labels[1..6] {
            let workers = label
                .strip_prefix("summed over ")
                .and_then(|rest| rest.split_once(' '))
                .and_then(|(count, _)| count.parse::<usize>().ok());
            assert!(
                workers.is_some_and(|count| count == 1 || count == 2),
                "{label}"
            );
        }
        assert!(rows[6].1 >= rows[0].1, "{rows:?}");
        assert!(rows[2].1 > 0, "{rows:?}");
        assert!(rows[3].1 > 0, "{rows:?}");
        assert!(rows[4].1 > 0, "{rows:?}");
        refused(
            &folder,
            &["survey", "--timings"],
            "`survey` takes no `--timings`",
        );
        let help = out(&seedbed(&folder, &["--help"]));
        assert!(help.iter().any(|line| line.contains("--timings")));
    }

    #[test]
    fn a_closed_pipe_is_not_a_failure() {
        let many: String = (0..3000)
            .map(|number| ONE.replace("def load", &format!("def load{number}")))
            .collect();
        let folder = project("pipe", &[("pyproject.toml", CONFIG), ("apps/a.py", &many)]);
        for (arguments, expected) in [(&["list"][..], 0), (&["check"], 1)] {
            let mut child = command(&folder, arguments)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("the binary runs");
            drop(child.stdout.take());
            let output = child.wait_with_output().expect("the binary ends");
            assert_eq!(output.status.code(), Some(expected), "{arguments:?}");
            assert!(!err(&output).contains("panic"), "{}", err(&output));
        }
    }

    fn ended(folder: &Path, arguments: &[&str]) -> Output {
        let mut child = command(folder, arguments)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("the binary runs");
        for _ in 0..1000 {
            if child.try_wait().expect("the binary is waited on").is_some() {
                return child.wait_with_output().expect("the binary ends");
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        child.kill().expect("the binary is stopped");
        panic!("seedbed {arguments:?} blocks");
    }

    #[cfg(unix)]
    #[test]
    fn a_file_of_the_project_that_is_not_regular_is_never_opened() {
        for path in ["pyproject.toml", "seedbed/baseline.json", ".gitignore"] {
            let folder = apps("fifo");
            fs::create_dir_all(folder.join("seedbed")).expect("writable");
            if folder.join(path).exists() {
                fs::remove_file(folder.join(path)).expect("removable");
            }
            let made = Command::new("mkfifo")
                .arg(folder.join(path))
                .status()
                .expect("mkfifo runs");
            assert!(made.success());
            let output = ended(&folder.join("apps"), &["check"]);
            assert_eq!(output.status.code(), Some(2), "{path}: {}", err(&output));
            assert!(
                err(&output).contains("not a regular file"),
                "{}",
                err(&output)
            );
            assert!(err(&output).contains(path), "{}", err(&output));
        }
    }

    #[test]
    fn a_full_run_that_finds_no_python_file_is_an_error() {
        let folder = project(
            "hidden_by_repository",
            &[
                (".git/HEAD", ""),
                (".gitignore", "*\n"),
                (
                    "proj/pyproject.toml",
                    "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\".\"]\n",
                ),
                ("proj/apps/a.py", ONE),
            ],
        );
        let proj = folder.join("proj");
        for arguments in [&["check"][..], &["check", "."], &["survey"], &["baseline"]] {
            refused(
                &proj,
                arguments,
                "no Python file found: ignore files hide them",
            );
        }
        skipped(
            &proj,
            &["check", "apps/a.py"],
            "seedbed: skipped `apps/a.py`: not a file of this project",
        );
        fs::write(folder.join(".gitignore"), "*.py\n").expect("writable");
        refused(
            &proj,
            &["check"],
            "no Python file found: ignore files hide them",
        );
        let folder = project(
            "no_python",
            &[("pyproject.toml", CONFIG), ("apps/notes.txt", "")],
        );
        let output = seedbed(&folder, &["check"]);
        assert_eq!(output.status.code(), Some(2));
        assert_eq!(err(&output), "seedbed: no Python file found\n");
    }

    fn patterned(name: &str, tests: &str) -> PathBuf {
        let config = format!(
            "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\"apps\"]\ntests = [{tests}]\n"
        );
        project(
            name,
            &[
                ("pyproject.toml", config.as_str()),
                ("apps/a.py", ONE),
                ("other/test_b.py", ONE),
                ("other/c.py", ONE),
            ],
        )
    }

    #[test]
    fn a_pattern_that_covers_nothing_fails_a_full_run_only() {
        let folder = patterned("unmatched", "\"**/conftest.py\"");
        for arguments in [&["check"][..], &["check", "."], &["survey"], &["baseline"]] {
            refused(
                &folder,
                arguments,
                "the pattern `**/conftest.py` covers no Python file",
            );
        }
        let output = seedbed(&folder, &["check", "apps/a.py"]);
        assert_eq!(out(&output), [row("apps/a.py")], "{}", err(&output));
    }

    #[test]
    fn explicit_paths_take_their_role_from_patterns() {
        let folder = patterned("patterned", "\"**/test_*.py\"");
        let output = seedbed(&folder, &["check", "other/test_b.py"]);
        assert_eq!(out(&output), [row("other/test_b.py")], "{}", err(&output));
        let output = seedbed(&folder, &["check", "other"]);
        assert_eq!(out(&output), [row("other/test_b.py")], "{}", err(&output));
        assert!(err(&output).contains("only the named paths"));
        skipped(
            &folder,
            &["check", "other/c.py"],
            "seedbed: skipped `other/c.py`: outside the source, tests and scripts roots",
        );
        for arguments in [&["check"][..], &["check", "apps", "other"]] {
            let output = seedbed(&folder, arguments);
            assert_eq!(out(&output), [row("apps/a.py"), row("other/test_b.py")]);
            assert!(
                !err(&output).contains("only the named paths"),
                "{arguments:?}"
            );
        }
    }
}
