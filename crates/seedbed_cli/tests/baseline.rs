#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    use seedbed_rules::all;

    const ONE: &str = "def load(rows: list[int]) -> object:\n    for row in rows:\n        if row:\n            yield row\n\n\n__all__ = [\"load\"]\n";
    const FIXED: &str = "def load(rows: list[int]) -> object:\n    for row in rows:\n        yield row, rows\n\n\n__all__ = [\"load\"]\n";
    const TWICE: &str = "def load(rows: list[int]) -> object:\n    for row in rows:\n        if row:\n            yield row\n\n        if rows:\n            yield rows\n\n\n__all__ = [\"load\"]\n";
    const BROKEN: &str = "x = = 1\n";
    const KEY: &str = "a.py::control flow nested deeper than 1 in load";
    const ROW: &str = "a.py:3:9: nesting: control flow nested deeper than 1 in load";

    fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("baseline_{name}"));
        if root.exists() {
            fs::remove_dir_all(&root).expect("the folder is removable");
        }
        write(
            &root,
            "pyproject.toml",
            "[project]\nrequires-python = \">=3.14\"\n[tool.seedbed]\nsource = [\".\"]\n",
        );
        for (path, text) in files {
            write(&root, path, text);
        }
        root
    }

    fn write(root: &Path, path: &str, text: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a file has a folder")).expect("writable");
        fs::write(path, text).expect("writable");
    }

    fn seedbed_under(ci: Option<&str>, root: &Path, arguments: &[&str]) -> Output {
        let mut command = Command::new(env!("CARGO_BIN_EXE_seedbed"));
        command.args(arguments).current_dir(root).env_remove("CI");
        if let Some(ci) = ci {
            command.env("CI", ci);
        }
        command.output().expect("the binary runs")
    }

    fn seedbed(root: &Path, arguments: &[&str]) -> Output {
        seedbed_under(None, root, arguments)
    }

    fn code(output: &Output) -> Option<i32> {
        output.status.code()
    }

    fn out(output: &Output) -> Vec<String> {
        let text = String::from_utf8(output.stdout.clone()).expect("UTF-8");
        text.lines().map(str::to_owned).collect()
    }

    fn err(output: &Output) -> String {
        String::from_utf8(output.stderr.clone()).expect("UTF-8")
    }

    fn baseline(root: &Path) -> String {
        fs::read_to_string(root.join("seedbed/baseline.json")).expect("a baseline was written")
    }

    fn written(entries: &[(&str, &str, usize)]) -> String {
        let mut rules: BTreeMap<&str, String> = all()
            .iter()
            .map(|rule| rule.name)
            .filter(|name| *name != "syntax-error")
            .map(|name| (name, "{}".to_owned()))
            .collect();
        for (rule, key, count) in entries {
            rules.insert(rule, format!("{{\n  \"{key}\": {count}\n }}"));
        }
        let lines: Vec<String> = rules
            .iter()
            .map(|(rule, keys)| format!(" \"{rule}\": {keys}"))
            .collect();
        format!("{{\n{}\n}}\n", lines.join(",\n"))
    }

    fn recorded(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = project(name, files);
        let output = seedbed(&root, &["baseline"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        root
    }

    #[test]
    fn baseline_records_each_rule_and_a_rule_without_findings_as_empty() {
        let root = recorded("records", &[("a.py", ONE)]);
        assert_eq!(baseline(&root), written(&[("nesting", KEY, 1)]));
        let clean = recorded("records_empty", &[("a.py", FIXED)]);
        assert_eq!(baseline(&clean), written(&[]));
    }

    #[test]
    fn a_recorded_finding_passes_and_is_not_printed() {
        let root = recorded("passes", &[("a.py", ONE)]);
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        assert!(out(&output).is_empty());
        assert!(err(&output).contains("nothing new (1 in the baseline)"));
    }

    #[test]
    fn a_new_finding_fails_and_is_printed() {
        let root = recorded("new", &[("a.py", ONE)]);
        write(&root, "b.py", ONE);
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(1));
        assert_eq!(out(&output), [ROW.replace("a.py", "b.py")]);
        assert!(err(&output).contains("flatten with early returns"));
    }

    #[test]
    fn a_moved_finding_does_not_fail() {
        let root = recorded("moved", &[("a.py", ONE)]);
        write(&root, "a.py", &format!("globals()\n\n\n{ONE}"));
        let output = seedbed_under(Some("1"), &root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
    }

    #[test]
    fn a_count_above_the_record_prints_every_finding_of_the_key() {
        let root = recorded("above", &[("a.py", ONE)]);
        write(&root, "a.py", TWICE);
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(1));
        assert_eq!(out(&output), [ROW.to_owned(), ROW.replace(":3:", ":6:")]);
        assert!(
            err(&output).contains("nesting: 1 new (1 in the baseline)"),
            "{}",
            err(&output)
        );
    }

    #[test]
    fn a_fixed_finding_lowers_the_count_on_a_local_run() {
        let root = recorded("lowers", &[("a.py", TWICE)]);
        write(&root, "a.py", ONE);
        let output = seedbed_under(Some(""), &root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        assert!(baseline(&root).contains(&format!("\"{KEY}\": 1")));
        assert!(err(&output).contains("seedbed/baseline.json"));
        write(&root, "a.py", FIXED);
        assert_eq!(code(&seedbed(&root, &["check"])), Some(0));
        assert_eq!(baseline(&root), written(&[]));
        let left: Vec<_> = fs::read_dir(root.join("seedbed"))
            .expect("readable")
            .collect();
        assert_eq!(left.len(), 1);
    }

    #[test]
    fn a_fixed_finding_fails_under_ci_and_leaves_the_file() {
        let root = recorded("ci", &[("a.py", ONE)]);
        let before = baseline(&root);
        write(&root, "a.py", FIXED);
        let output = seedbed_under(Some("1"), &root, &["check"]);
        assert_eq!(code(&output), Some(1));
        assert!(err(&output).contains("run `seedbed baseline`"));
        assert_eq!(baseline(&root), before);
        assert_eq!(code(&seedbed(&root, &["baseline"])), Some(0));
        assert_eq!(baseline(&root), written(&[]));
        assert_eq!(code(&seedbed_under(Some("1"), &root, &["check"])), Some(0));
    }

    #[test]
    fn baseline_leaves_a_recorded_rule_unless_forced() {
        let root = recorded("forced", &[("a.py", FIXED)]);
        write(&root, "a.py", ONE);
        let output = seedbed(&root, &["baseline"]);
        assert_eq!(code(&output), Some(0));
        assert_eq!(baseline(&root), written(&[]));
        assert_eq!(code(&seedbed(&root, &["check"])), Some(1));
        assert_eq!(code(&seedbed(&root, &["baseline", "--force"])), Some(0));
        assert!(baseline(&root).contains(&format!("\"{KEY}\": 1")));
        assert_eq!(code(&seedbed(&root, &["check"])), Some(0));
    }

    #[test]
    fn a_syntax_error_is_never_recorded() {
        let root = project("syntax", &[("a.py", BROKEN)]);
        let output = seedbed(&root, &["baseline", "--force"]);
        assert_eq!(code(&output), Some(1));
        assert!(err(&output).contains("syntax-error cannot be recorded"));
        assert!(!baseline(&root).contains("\"syntax-error\""));
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(1));
        assert_eq!(out(&output), ["a.py:1:1: syntax-error: invalid syntax"]);
    }

    #[test]
    fn a_baseline_that_records_a_syntax_error_is_refused() {
        let root = project("syntax_by_hand", &[("a.py", BROKEN)]);
        write(
            &root,
            "seedbed/baseline.json",
            "{\"syntax-error\": {\"a.py::invalid syntax\": 1}}\n",
        );
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(2));
        assert!(err(&output).contains("syntax-error cannot be recorded"));
    }

    #[test]
    fn a_file_that_stops_parsing_keeps_its_counts() {
        let root = recorded("refused", &[("a.py", ONE)]);
        let before = baseline(&root);
        write(&root, "a.py", BROKEN);
        for arguments in [&["check"][..], &["baseline", "--force"], &["baseline"]] {
            let output = seedbed(&root, arguments);
            assert_eq!(code(&output), Some(1), "{arguments:?}");
            assert_eq!(baseline(&root), before, "{arguments:?}");
        }
    }

    #[test]
    fn explicit_paths_lower_only_what_they_looked_at() {
        let root = recorded("paths", &[("a.py", ONE), ("b.py", ONE)]);
        write(&root, "a.py", FIXED);
        write(&root, "b.py", FIXED);
        let output = seedbed(&root, &["check", "a.py"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        let left = baseline(&root);
        assert!(!left.contains(KEY));
        assert!(left.contains(&KEY.replace("a.py", "b.py")));
        let output = seedbed_under(Some("true"), &root, &["check", "a.py"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
    }

    #[test]
    fn entries_of_a_rule_this_binary_does_not_have_are_kept() {
        let root = project("foreign", &[("a.py", FIXED)]);
        write(
            &root,
            "seedbed/baseline.json",
            "{\"house-own\": {\"a.py::x\": 2}, \"nesting\": {\"a.py::gone\": 1}}",
        );
        let lowered = "{\n \"house-own\": {\n  \"a.py::x\": 2\n },\n \"nesting\": {}\n}\n";
        assert_eq!(code(&seedbed(&root, &["check"])), Some(0));
        assert_eq!(baseline(&root), lowered);
        assert_eq!(code(&seedbed(&root, &["baseline", "--force"])), Some(0));
        assert_eq!(baseline(&root), written(&[("house-own", "a.py::x", 2)]));
    }

    #[test]
    fn escapes_in_the_file_are_read() {
        let root = project("escapes", &[("é😀.py", ONE)]);
        let key = KEY.replace("a.py", "\\u00e9\\ud83d\\ude00.py");
        write(
            &root,
            "seedbed/baseline.json",
            &format!("{{\"nesting\":{{\"{key}\":1}}}}"),
        );
        let output = seedbed_under(Some("1"), &root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
    }

    #[test]
    fn a_malformed_file_is_refused_and_left_alone() {
        let root = project("malformed", &[("a.py", ONE)]);
        let malformed = [
            "",
            "{",
            "[]",
            "{}x",
            "{\"nesting\": []}",
            "{\"nesting\": {\"k\": -1}}",
            "{\"nesting\": {\"k\": 1.5}}",
            "{\"nesting\": {\"k\": 01}}",
            "{\"nesting\": {\"k\": \"1\"}}",
            "{\"nesting\": {\"k\": 99999999999999999999999999}}",
            "{\"nesting\": {\"k\": 1,}}",
            "{\"nesting\": {\"k\": 1, \"k\": 2}}",
            "{\"nesting\": {}, \"nesting\": {}}",
            "{\"nesting\": {\"\\q\": 1}}",
            "{\"nesting\": {\"\\ud83d\": 1}}",
            "{\"nesting\": {\"\\u12\": 1}}",
            "{\"nesting\": {\"a\nb\": 1}}",
            "<<<<<<< HEAD\n{}\n",
        ];
        for text in malformed {
            write(&root, "seedbed/baseline.json", text);
            for arguments in [&["check"][..], &["baseline"], &["baseline", "--force"]] {
                let output = seedbed(&root, arguments);
                assert_eq!(code(&output), Some(2), "{text:?} {arguments:?}");
                assert!(
                    err(&output).contains("seedbed/baseline.json"),
                    "{text:?}: {}",
                    err(&output)
                );
                assert!(out(&output).is_empty());
                assert_eq!(baseline(&root), text);
            }
        }
    }

    #[test]
    fn a_baseline_that_cannot_be_read_is_refused() {
        let root = project("unreadable", &[("a.py", ONE)]);
        fs::create_dir_all(root.join("seedbed/baseline.json")).expect("writable");
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(2));
        assert!(err(&output).contains("seedbed/baseline.json"));
    }

    #[test]
    fn a_deleted_file_lowers_the_count_and_fails_under_ci() {
        let root = recorded("deleted", &[("a.py", ONE), ("b.py", ONE)]);
        let before = baseline(&root);
        fs::remove_file(root.join("b.py")).expect("removable");
        let output = seedbed_under(Some("1"), &root, &["check"]);
        assert_eq!(code(&output), Some(1));
        assert!(err(&output).contains("b.py::"), "{}", err(&output));
        assert_eq!(baseline(&root), before);
        assert_eq!(code(&seedbed(&root, &["check"])), Some(0));
        assert!(!baseline(&root).contains("b.py::"));
    }

    #[test]
    fn a_named_folder_examines_the_files_deleted_from_it() {
        let root = recorded(
            "deleted_under",
            &[("sub/a.py", ONE), ("sub/b.py", ONE), ("c.py", ONE)],
        );
        let before = baseline(&root);
        fs::remove_file(root.join("sub/b.py")).expect("removable");
        fs::remove_file(root.join("c.py")).expect("removable");
        let output = seedbed_under(Some("1"), &root, &["check", "sub"]);
        assert_eq!(code(&output), Some(1), "{}", err(&output));
        assert!(err(&output).contains("sub/b.py::"), "{}", err(&output));
        assert!(!err(&output).contains("    nesting: c.py::"));
        assert_eq!(baseline(&root), before);
        assert_eq!(code(&seedbed(&root, &["check", "sub"])), Some(0));
        let left = baseline(&root);
        assert!(!left.contains("sub/b.py::"), "{left}");
        assert!(left.contains("sub/a.py::"), "{left}");
        assert!(left.contains("\"c.py::"), "{left}");
        fs::remove_file(root.join("sub/a.py")).expect("removable");
        assert_eq!(code(&seedbed(&root, &["check", "sub"])), Some(0));
        assert!(!baseline(&root).contains("sub/"));
    }

    #[test]
    fn a_renamed_file_leaves_the_record_as_it_was() {
        let root = recorded("renamed", &[("a.py", ONE)]);
        let before = baseline(&root);
        fs::rename(root.join("a.py"), root.join("b.py")).expect("renamable");
        for ci in [None, Some("1")] {
            let output = seedbed_under(ci, &root, &["check"]);
            assert_eq!(code(&output), Some(1));
            assert_eq!(out(&output), [ROW.replace("a.py", "b.py")]);
            assert_eq!(
                err(&output),
                "nesting: 1 new (1 in the baseline): flatten with early returns, continue or helpers\n"
            );
            assert_eq!(baseline(&root), before);
        }
        assert_eq!(code(&seedbed(&root, &["baseline", "--force"])), Some(0));
        assert_eq!(code(&seedbed_under(Some("1"), &root, &["check"])), Some(0));
    }

    #[test]
    fn the_project_root_as_a_path_fails_a_stale_count_under_ci() {
        let root = recorded("root_path", &[("a.py", ONE)]);
        write(&root, "a.py", FIXED);
        let output = seedbed_under(Some("1"), &root, &["check", "."]);
        assert_eq!(code(&output), Some(1), "{}", err(&output));
        assert!(err(&output).contains("run `seedbed baseline`"));
    }

    const RUN: &str = "import subprocess\n\n__all__ = [\"subprocess\"]\n";
    const RUN_KEY: &str =
        "app/run.py::subprocess starts a process outside the modules in owners.processes";
    const GONE_KEY: &str = "pyproject.toml::owners.processes names `app/gone.py`, which covers nothing; delete the entry";
    const RUN_ROW: &str = "app/run.py:1:1: process-starts: subprocess starts a process outside the modules in owners.processes";

    fn processes(name: &str) -> PathBuf {
        project(
            name,
            &[
                (
                    "pyproject.toml",
                    "[tool.seedbed]\nsource = [\"app\"]\n\n[tool.seedbed.owners]\nprocesses = [\"app/gone.py\"]\n",
                ),
                ("app/run.py", RUN),
                ("app/other.py", "x = 1\n"),
            ],
        )
    }

    fn recorded_processes(name: &str) -> PathBuf {
        let root = processes(name);
        let output = seedbed(&root, &["baseline"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        root
    }

    fn both_recorded(root: &Path) {
        let text = baseline(root);
        for key in [RUN_KEY, GONE_KEY] {
            assert!(text.contains(&format!("\"{key}\": 1")), "{key}\n{text}");
        }
    }

    #[test]
    fn a_process_start_is_found_on_a_partial_run_and_beside_a_refused_file() {
        let root = processes("process_partial");
        let output = seedbed(&root, &["check", "app/run.py"]);
        assert_eq!(code(&output), Some(1), "{}", err(&output));
        assert_eq!(out(&output), [RUN_ROW]);
        write(&root, "app/other.py", BROKEN);
        let output = seedbed(&root, &["check"]);
        assert!(
            out(&output).contains(&RUN_ROW.to_owned()),
            "{:?}",
            out(&output)
        );
    }

    #[test]
    fn a_partial_run_keeps_both_parts_of_the_record() {
        let root = recorded_processes("process_kept_partial");
        both_recorded(&root);
        let before = baseline(&root);
        for path in ["app/run.py", "app/other.py"] {
            let output = seedbed_under(Some("1"), &root, &["check", path]);
            assert_eq!(code(&output), Some(0), "{path}: {}", err(&output));
            assert_eq!(code(&seedbed(&root, &["check", path])), Some(0));
            assert_eq!(baseline(&root), before, "{path}");
        }
    }

    #[test]
    fn a_refused_file_keeps_both_parts_of_the_record_without_counting_twice() {
        let root = recorded_processes("process_kept_refused");
        let before = baseline(&root);
        write(&root, "app/other.py", BROKEN);
        let output = seedbed_under(Some("1"), &root, &["check"]);
        assert_eq!(
            out(&output),
            ["app/other.py:1:1: syntax-error: invalid syntax"]
        );
        assert!(!err(&output).contains("fewer"), "{}", err(&output));
        assert!(
            !err(&output).contains("seedbed baseline"),
            "{}",
            err(&output)
        );
        for arguments in [&["baseline"][..], &["baseline", "--force"][..]] {
            seedbed(&root, arguments);
            assert_eq!(baseline(&root), before, "{arguments:?}");
        }
    }

    #[test]
    fn a_fixed_process_start_lowers_its_count_beside_a_refused_file() {
        let root = recorded_processes("process_fixed_refused");
        write(&root, "app/other.py", BROKEN);
        write(&root, "app/run.py", "x = 1\n");
        seedbed(&root, &["baseline"]);
        let text = baseline(&root);
        assert!(!text.contains(RUN_KEY), "{text}");
        assert!(text.contains(GONE_KEY), "{text}");
    }

    #[test]
    fn a_deleted_file_loses_its_process_start_count_beside_a_refused_file() {
        let root = recorded_processes("process_deleted_refused");
        write(&root, "app/other.py", BROKEN);
        fs::remove_file(root.join("app/run.py")).expect("the file is removed");
        seedbed(&root, &["baseline"]);
        let text = baseline(&root);
        assert!(!text.contains(RUN_KEY), "{text}");
        assert!(text.contains(GONE_KEY), "{text}");
    }

    #[cfg(unix)]
    #[test]
    fn findings_are_printed_when_the_baseline_cannot_be_written() {
        use std::os::unix::fs::PermissionsExt;

        let locked = recorded("unwritable", &[("a.py", TWICE)]);
        write(&locked, "a.py", ONE);
        write(&locked, "s.py", BROKEN);
        let folder = locked.join("seedbed");
        let mode = |bits| fs::set_permissions(&folder, fs::Permissions::from_mode(bits));
        mode(0o555).expect("the mode is set");
        let output = seedbed(&locked, &["check"]);
        mode(0o755).expect("the mode is set");
        assert_eq!(code(&output), Some(2));
        assert_eq!(out(&output), ["s.py:1:1: syntax-error: invalid syntax"]);
        assert!(
            err(&output).contains("seedbed/baseline.json"),
            "{}",
            err(&output)
        );
        assert!(!err(&output).contains("commit it"), "{}", err(&output));
        assert!(!err(&output).contains("nothing new"), "{}", err(&output));
    }

    #[test]
    fn a_path_that_holds_two_colons_keeps_its_counts() {
        let root = recorded("colons", &[("a::b.py", ONE)]);
        let before = baseline(&root);
        write(&root, "a::b.py", BROKEN);
        assert_eq!(code(&seedbed(&root, &["check"])), Some(1));
        assert_eq!(baseline(&root), before);
        write(&root, "a::b.py", FIXED);
        assert_eq!(code(&seedbed(&root, &["check", "a::b.py"])), Some(0));
        assert_eq!(baseline(&root), written(&[]));
    }

    #[test]
    fn rules_this_binary_does_not_know_are_named_and_not_counted() {
        let root = project("unknown_rules", &[("a.py", ONE)]);
        write(
            &root,
            "seedbed/baseline.json",
            &format!(
                "{{\"house-own\": {{\"a.py::x\": 2}}, \"nesting\": {{\"{KEY}\": 1}}, \"other\": {{}}}}"
            ),
        );
        let named = "seedbed: the baseline holds rules this binary does not know, kept as they are: house-own, other\n";
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        assert_eq!(
            err(&output),
            format!("{named}seedbed: nothing new (1 in the baseline)\n")
        );
        let output = seedbed(&root, &["baseline"]);
        assert_eq!(code(&output), Some(0));
        assert_eq!(err(&output), named);
        assert!(baseline(&root).contains("\"a.py::x\": 2"));
    }

    #[cfg(unix)]
    fn link(root: &Path, path: &str, target: &Path) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a file has a folder")).expect("writable");
        std::os::unix::fs::symlink(target, path).expect("a link can be made");
    }

    #[cfg(unix)]
    fn outside(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("outside_{name}"));
        if folder.exists() {
            fs::remove_dir_all(&folder).expect("the folder is removable");
        }
        fs::create_dir_all(&folder).expect("writable");
        for (path, text) in files {
            write(&folder, path, text);
        }
        folder
    }

    #[cfg(unix)]
    fn refuses_a_link(root: &Path, reason: &str) {
        for arguments in [&["check"][..], &["baseline"], &["baseline", "--force"]] {
            let output = seedbed(root, arguments);
            assert_eq!(code(&output), Some(2), "{arguments:?}: {}", err(&output));
            assert!(err(&output).contains(reason), "{}", err(&output));
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_folder_that_is_a_symlink_is_refused_and_nothing_is_written_through_it() {
        let target = outside("folder", &[]);
        let root = project("linked_folder", &[("a.py", ONE)]);
        link(&root, "seedbed", &target);
        refuses_a_link(&root, "the seedbed folder is a symbolic link");
        assert_eq!(fs::read_dir(&target).expect("readable").count(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn a_baseline_that_is_a_symlink_is_refused_and_its_target_is_unchanged() {
        let target = outside("file", &[("kept.json", "{}\n")]).join("kept.json");
        let root = project("linked_file", &[("a.py", ONE)]);
        link(&root, "seedbed/baseline.json", &target);
        refuses_a_link(&root, "seedbed/baseline.json: it is a symbolic link");
        assert_eq!(fs::read_to_string(&target).expect("readable"), "{}\n");
    }

    #[cfg(unix)]
    #[test]
    fn a_dangling_symlink_is_refused() {
        let missing = outside("dangling", &[]).join("missing");
        let folder = project("dangling_folder", &[("a.py", ONE)]);
        link(&folder, "seedbed", &missing);
        refuses_a_link(&folder, "the seedbed folder is a symbolic link");
        let file = project("dangling_file", &[("a.py", ONE)]);
        link(&file, "seedbed/baseline.json", &missing);
        refuses_a_link(&file, "it is a symbolic link");
        assert!(!missing.exists());
    }

    #[cfg(unix)]
    #[test]
    fn a_project_reached_through_a_symlink_keeps_working() {
        let root = project("real_root", &[("a.py", ONE)]);
        let through = outside("through", &[]).join("project");
        std::os::unix::fs::symlink(&root, &through).expect("a link can be made");
        assert_eq!(code(&seedbed(&through, &["baseline"])), Some(0));
        assert_eq!(code(&seedbed(&through, &["check"])), Some(0));
        assert!(baseline(&root).contains(KEY));
    }

    #[cfg(unix)]
    fn baseline_beside_links(root: &Path, target: &Path, names: &str) -> Output {
        let script = format!(
            "for name in {names}; do ln -s \"$1\" \"seedbed/baseline.json.$$.$name\" || exit 9; done; exec \"$2\" baseline"
        );
        Command::new("sh")
            .args(["-c", &script, "sh"])
            .arg(target)
            .arg(env!("CARGO_BIN_EXE_seedbed"))
            .current_dir(root)
            .env_remove("CI")
            .output()
            .expect("the shell runs")
    }

    #[cfg(unix)]
    #[test]
    fn a_symlink_at_the_temporary_path_is_not_written_through() {
        let target = outside("temporary", &[("kept", "kept\n")]).join("kept");
        let root = project("linked_temporary", &[("a.py", ONE)]);
        fs::create_dir_all(root.join("seedbed")).expect("writable");
        let output = baseline_beside_links(&root, &target, "tmp");
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        assert_eq!(fs::read_to_string(&target).expect("readable"), "kept\n");
        let written = fs::symlink_metadata(root.join("seedbed/baseline.json")).expect("written");
        assert!(written.is_file());
        assert!(baseline(&root).contains(KEY));
    }

    #[cfg(unix)]
    #[test]
    fn a_baseline_is_not_written_when_every_temporary_name_is_taken() {
        let target = outside("taken", &[("kept", "kept\n")]).join("kept");
        let root = project("taken_temporary", &[("a.py", ONE)]);
        fs::create_dir_all(root.join("seedbed")).expect("writable");
        let names = "tmp 1.tmp 2.tmp 3.tmp 4.tmp 5.tmp 6.tmp 7.tmp";
        let output = baseline_beside_links(&root, &target, names);
        assert_eq!(code(&output), Some(2), "{}", err(&output));
        assert!(
            err(&output).contains("seedbed/baseline.json: "),
            "{}",
            err(&output)
        );
        assert_eq!(fs::read_to_string(&target).expect("readable"), "kept\n");
        assert!(!root.join("seedbed/baseline.json").exists());
        let left = fs::read_dir(root.join("seedbed"))
            .expect("readable")
            .count();
        assert_eq!(left, 8);
    }
}
