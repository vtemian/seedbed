#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::fs;
    use std::time::{Duration, Instant};

    use seedbed_project::{Config, Role, SourceFile};
    use seedbed_rules::{Rule, Runner, all};

    fn findings(rule: &str, source: &str) -> usize {
        let folder = format!(
            "seedbed_scale_{rule}_{}_{}",
            source.len(),
            std::process::id()
        );
        let folder = std::env::temp_dir().join(folder);
        fs::create_dir_all(&folder).expect("writable");
        fs::write(folder.join("a.py"), source).expect("writable");
        let rules: Vec<&Rule> = all()
            .iter()
            .copied()
            .filter(|one| one.name == rule)
            .collect();
        let config = "[tool.seedbed]\nsource = [\".\"]\nrecords = [\"job\"]\n";
        let runner = Runner {
            root: &folder,
            config: &Config::parse(config).expect("valid"),
            rules: &rules,
        };
        let files = vec![SourceFile {
            path: "a.py".to_owned(),
            role: Role::Production,
        }];
        let started = Instant::now();
        let report = runner.run(files).expect("readable");
        assert!(started.elapsed() < Duration::from_secs(30));
        fs::remove_dir_all(&folder).expect("removable");
        report.diagnostics.len()
    }

    #[test]
    fn vocabulary_reads_a_long_chain_of_classes_in_linear_time() {
        let mut source =
            "from enum import StrEnum\nclass C0(StrEnum):\n    WORD = \"word\"\n".to_owned();
        for at in 1..12_000 {
            writeln!(source, "class C{at}(C{}): pass", at - 1).expect("a string is writable");
        }
        assert_eq!(findings("vocabulary", &source), 0);
    }

    #[test]
    fn record_shapes_settles_a_key_bound_many_times_once() {
        let mut source = "def f(job):\n".to_owned();
        for _ in 0..12_000 {
            source.push_str("    KEY = \"a\"\n    job[KEY]\n");
        }
        assert_eq!(findings("record-shapes", &source), 12_000);
    }

    #[test]
    fn one_liners_compares_a_function_defined_many_times_once() {
        let source = "def f(a):\n    return str(a)\n".repeat(20_000);
        assert_eq!(findings("one-liners", &source), 20_000);
    }

    #[test]
    fn one_liners_reads_a_function_that_calls_itself_in_linear_time() {
        let source = "def f():\n    return f()\n".repeat(20_000);
        assert_eq!(findings("one-liners", &source), 20_000);
    }
}
