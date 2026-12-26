#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    use seedbed_project::{Config, Role, SourceFile, Tree};
    use seedbed_rules::{Rule, Runner, all, unexempted};

    fn found(root: &Path, source: &str, paths: &[&str], rules: &[&'static Rule]) -> Vec<String> {
        let config = Config::parse(&format!("[tool.seedbed]\nsource = [\"{source}\"]\n"));
        let config = config.expect("valid");
        let tree = Tree::new(root, &config).expect("readable");
        let runner = Runner {
            root,
            config: &config,
            rules,
        };
        let files = paths.iter().map(|path| SourceFile {
            path: (*path).to_owned(),
            role: Role::Production,
        });
        let report = runner.run(files.collect(), &tree).expect("readable");
        let found = report.diagnostics.iter();
        found
            .filter(|found| found.rule == "unused")
            .map(|found| found.message.replace("unused ", ""))
            .collect()
    }

    fn fixtures() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("resources/structure/unused")
    }

    fn without_exemptions(source: &str, paths: &[&str]) -> Vec<String> {
        assert_eq!(found(&fixtures(), source, paths, all()), [""; 0]);
        found(&fixtures(), source, paths, unexempted())
    }

    #[test]
    fn each_exemption_is_what_keeps_its_fixture_clean() {
        let cases: [(&str, &str); 11] = [
            (
                "ok__3.py",
                "function '__getattr__', function '__new__', attribute '__dict__'",
            ),
            (
                "ok__4.py",
                "variable 'first', variable 'second', variable 'third', variable 'fourth', variable 'fifth', variable 'sixth', variable 'model_config', variable 'seventh', variable 'eighth', variable 'ninth', variable 'type_annotation_map', variable 'tenth', variable 'eleventh', variable 'twelfth', variable 'THIRTEENTH', variable 'list_display'",
            ),
            (
                "ok__5.py",
                "class 'Meta', variable 'ordering', class 'Meta', variable 'abstract'",
            ),
            (
                "ok__6.py",
                "variable 'size', variable 'places', variable 'whence', variable 'extra', variable 'offset', variable 'force', variable 'mode', variable 'hard', variable 'path', variable 'path'",
            ),
            (
                "ok__8.py",
                "variable 'revision', variable 'down_revision', variable 'branch_labels', variable 'depends_on', function 'upgrade', function 'downgrade'",
            ),
            (
                "ok__9.py",
                "variable 'impl', variable 'cache_ok', method 'process_bind_param', method 'process_result_value', variable 'cache_ok', variable 'impl'",
            ),
            (
                "ok__10.py",
                "attribute 'intra_op_num_threads', attribute 'inter_op_num_threads'",
            ),
            (
                "ok__11.py",
                "function 'on_get', function 'on_post', function 'on_put', function 'on_patch', function 'on_delete', function 'on_head', function 'on_options', function 'on_route', function 'on_websocket', function 'on_middleware', function 'on_exception_handler', function 'on_on_event', function 'on_task', function 'on_command', function 'on_callback', function 'on_fixture', function 'on_listens_for', function 'nested', function 'bare', function 'scoped', method 'one', method 'two', method 'three', property 'four', function 'five', method 'six', function 'seven', method 'eight', method 'nine'",
            ),
            ("ok__13.py", ""),
            (
                "ok__14.py",
                "variable 'first', variable 'second', variable 'third', variable 'fourth', variable 'fifth', variable 'sixth', variable 'seventh', variable 'eighth', variable 'ninth', variable 'tenth', variable 'eleventh', variable 'twelfth', variable 'thirteenth', variable 'fourteenth'",
            ),
            (
                "ok__15.py",
                "class 'Meta', variable 'model', variable 'first', class 'Meta', variable 'second', variable 'third', class 'Inner', variable 'fourth', method 'fifth', variable 'sixth', variable 'model_config'",
            ),
        ];
        for (path, expected) in cases {
            assert_eq!(without_exemptions(".", &[path]).join(", "), expected);
        }
        let stub = [
            "ok__7/src/shapes.py",
            "ok__7/src/shapes.pyi",
            "ok__7/tests/test_shapes.py",
        ];
        assert_eq!(
            without_exemptions("ok__7/src", &stub),
            ["variable 'scale'", "variable 'wide'", "variable 'others'"]
        );
        let settings = [
            "ok__12/src/site/__init__.py",
            "ok__12/src/site/apps.py",
            "ok__12/src/site/auth.py",
            "ok__12/src/site/quiet.py",
            "ok__12/src/site/settings/__init__.py",
            "ok__12/src/site/settings/base.py",
            "ok__12/src/site/settings/web.py",
            "ok__12/src/site/wsgi.py",
        ];
        assert_eq!(
            without_exemptions("ok__12/src", &settings),
            [
                "class 'SiteConfig'",
                "class 'Backend'",
                "function 'make_form'",
                "class 'Quiet'",
                "variable 'application'"
            ]
        );
    }

    #[test]
    fn a_large_project_is_checked_in_linear_time_and_always_in_one_order() {
        let folder = std::env::temp_dir().join(format!("seedbed_unused_{}", std::process::id()));
        fs::create_dir_all(&folder).expect("writable");
        let mut source =
            "from pydantic import BaseModel\nINSTALLED_APPS = []\nclass C0(BaseModel): pass\n"
                .to_owned();
        for at in 1..5_000 {
            write!(
                source,
                "class C{at}(C{}):\n    f{at}: int\n    def m{at}(self, a{at}): 'x.y'\n",
                at - 1
            )
            .expect("a string is writable");
        }
        let paths: Vec<String> = (0..2).map(|at| format!("m{at}.py")).collect();
        for path in &paths {
            fs::write(folder.join(path), &source).expect("writable");
        }
        let paths: Vec<&str> = paths.iter().map(String::as_str).collect();
        let started = Instant::now();
        let first = found(&folder, ".", &paths, unexempted());
        assert!(started.elapsed() < Duration::from_secs(30));
        assert_eq!(first.len(), 2 * (3 * 4_999 + 2));
        assert_eq!(first, found(&folder, ".", &paths, unexempted()));
        let rules: Vec<&Rule> = all()
            .iter()
            .copied()
            .filter(|rule| rule.name == "unused")
            .collect();
        let started = Instant::now();
        let kept = found(&folder, ".", &paths, &rules);
        assert!(started.elapsed() < Duration::from_secs(30));
        assert_eq!(kept.len(), 2 * (2 * 4_999 + 2));
        fs::remove_dir_all(&folder).expect("removable");
    }
}
