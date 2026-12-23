#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    const ONE: &str = "def f(a):\n    if a:\n        if a:\n            pass\n";
    const FIXED: &str = "def f(a):\n    if a:\n        pass\n";
    const BROKEN: &str = "x = = 1\n";
    const KEY: &str = "a.py::control flow nested deeper than 1 in f";
    const ROW: &str = "a.py:3:9: nesting: control flow nested deeper than 1 in f";

    fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("baseline_{name}"));
        if root.exists() {
            fs::remove_dir_all(&root).expect("the folder is removable");
        }
        write(
            &root,
            "pyproject.toml",
            "[tool.seedbed]\nsource = [\".\"]\n",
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

    fn recorded(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let root = project(name, files);
        let output = seedbed(&root, &["baseline"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        root
    }

    #[test]
    fn baseline_records_each_rule_and_a_rule_without_findings_as_empty() {
        let root = recorded("records", &[("a.py", ONE)]);
        assert_eq!(
            baseline(&root),
            format!("{{\n \"nesting\": {{\n  \"{KEY}\": 1\n }}\n}}\n")
        );
        let clean = recorded("records_empty", &[("a.py", FIXED)]);
        assert_eq!(baseline(&clean), "{\n \"nesting\": {}\n}\n");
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
        write(&root, "a.py", &format!("import os\n\n\n{ONE}"));
        let output = seedbed_under(Some("1"), &root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
    }

    #[test]
    fn a_count_above_the_record_prints_every_finding_of_the_key() {
        let root = recorded("above", &[("a.py", ONE)]);
        write(&root, "a.py", &format!("{ONE}\n\n{ONE}"));
        let output = seedbed(&root, &["check"]);
        assert_eq!(code(&output), Some(1));
        assert_eq!(out(&output), [ROW.to_owned(), ROW.replace(":3:", ":9:")]);
    }

    #[test]
    fn a_fixed_finding_lowers_the_count_on_a_local_run() {
        let root = recorded("lowers", &[("a.py", &format!("{ONE}\n\n{ONE}"))]);
        write(&root, "a.py", ONE);
        let output = seedbed_under(Some(""), &root, &["check"]);
        assert_eq!(code(&output), Some(0), "{}", err(&output));
        assert!(baseline(&root).contains(&format!("\"{KEY}\": 1")));
        assert!(err(&output).contains("seedbed/baseline.json"));
        write(&root, "a.py", FIXED);
        assert_eq!(code(&seedbed(&root, &["check"])), Some(0));
        assert_eq!(baseline(&root), "{\n \"nesting\": {}\n}\n");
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
        assert_eq!(baseline(&root), "{\n \"nesting\": {}\n}\n");
        assert_eq!(code(&seedbed_under(Some("1"), &root, &["check"])), Some(0));
    }

    #[test]
    fn baseline_leaves_a_recorded_rule_unless_forced() {
        let root = recorded("forced", &[("a.py", FIXED)]);
        write(&root, "a.py", ONE);
        let output = seedbed(&root, &["baseline"]);
        assert_eq!(code(&output), Some(0));
        assert_eq!(baseline(&root), "{\n \"nesting\": {}\n}\n");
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
        assert!(!baseline(&root).contains("syntax-error"));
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
        for arguments in [&["check"][..], &["baseline", "--force"]] {
            assert_eq!(code(&seedbed(&root, arguments)), Some(0));
            assert_eq!(
                baseline(&root),
                "{\n \"house-own\": {\n  \"a.py::x\": 2\n },\n \"nesting\": {}\n}\n"
            );
        }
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
}
