#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::sync::OnceLock;

    use seedbed_project::{Config, Role, SourceFile, Tree, unmatched_pattern};
    use seedbed_rules::{Origin, Report, Rule, Runner, all};

    const ROLES: [Role; 4] = [Role::Production, Role::Test, Role::Script, Role::Migration];
    const SYNTAX_ERROR: &str = "syntax-error";
    const NOT_BY_RULE: [&str; 3] = ["project-template", "ruff", "ruff_added"];

    #[derive(Default)]
    struct Fixtures {
        bad: Vec<String>,
        ok: Vec<String>,
        bad_projects: Vec<String>,
        ok_projects: Vec<String>,
    }

    impl Fixtures {
        fn add_project(&mut self, name: &str, path: String) {
            if is_numbered(name, "bad__", "") {
                self.bad_projects.push(path);
                return;
            }
            assert!(is_numbered(name, "ok__", ""), "{path} is not a fixture");
            self.ok_projects.push(path);
        }
    }

    fn resources() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("resources")
    }

    fn entries(folder: &Path) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(folder)
            .expect("the folder is readable")
            .map(|entry| entry.expect("the entry is readable").file_name())
            .map(|name| name.into_string().expect("the name is UTF-8"))
            .collect();
        names.sort_unstable();
        names
    }

    fn is_numbered(name: &str, prefix: &str, suffix: &str) -> bool {
        name.strip_prefix(prefix)
            .and_then(|rest| rest.strip_suffix(suffix))
            .is_some_and(|number| number.parse::<u32>().is_ok())
    }

    fn fixtures(folder: &str) -> Fixtures {
        let names = entries(&resources().join(folder));
        let mut found = Fixtures::default();
        for name in &names {
            let path = format!("{folder}/{name}");
            if resources().join(&path).is_dir() {
                assert!(
                    !names.contains(&format!("{name}.py")),
                    "{path} is a folder and a file fixture"
                );
                found.add_project(name, path);
            } else if is_numbered(name, "bad__", ".py") {
                found.bad.push(path);
            } else if is_numbered(name, "ok__", ".py") {
                found.ok.push(path);
            } else {
                let stem = name.strip_suffix(".txt").unwrap_or_default();
                assert!(
                    is_numbered(name, "bad__", ".txt")
                        && (names.contains(&format!("{stem}.py"))
                            || resources().join(folder).join(stem).is_dir()),
                    "{path} is not a fixture"
                );
            }
        }
        found
    }

    fn by_rule() -> BTreeMap<String, Fixtures> {
        let mut found = BTreeMap::new();
        let groups = entries(&resources()).into_iter();
        for group in groups.filter(|group| !NOT_BY_RULE.contains(&group.as_str())) {
            for rule in entries(&resources().join(&group)) {
                let fixtures = fixtures(&format!("{group}/{rule}"));
                let earlier = found.insert(rule.clone(), fixtures);
                assert!(earlier.is_none(), "{rule} has fixtures in two groups");
            }
        }
        found
    }

    fn findings(rule: &Rule, path: &str, file_role: Role) -> Vec<String> {
        static TREE: OnceLock<Tree> = OnceLock::new();
        let config = Config::parse("[tool.seedbed]\nsource = [\".\"]\n").expect("valid");
        let tree = TREE.get_or_init(|| Tree::new(&resources(), &config).expect("readable"));
        let runner = Runner {
            root: &resources(),
            config: &config,
            rules: all(),
        };
        let file = SourceFile {
            path: path.to_owned(),
            role: file_role,
        };
        let report = runner
            .run(vec![file], tree)
            .expect("the fixture is readable");
        lines(rule, &report, false)
    }

    fn lines(rule: &Rule, report: &Report, with_path: bool) -> Vec<String> {
        report
            .diagnostics
            .iter()
            .filter(|found| found.rule == rule.name || found.rule == SYNTAX_ERROR)
            .map(|found| {
                let position = found.position;
                let place = format!("{}:{}: {}", position.line, position.column, found.message);
                if with_path {
                    format!("{}:{place}", report.path(found.path))
                } else {
                    place
                }
            })
            .collect()
    }

    fn copied(path: &str) -> PathBuf {
        let name = path.replace('/', "_");
        let copy = std::env::temp_dir().join(format!("seedbed_{}_{name}", std::process::id()));
        if copy.exists() {
            fs::remove_dir_all(&copy).expect("the old copy is removable");
        }
        assert!(
            copy.ancestors().all(|above| !above.join(".git").exists()),
            "{} is inside a repository",
            copy.display()
        );
        let mut waiting = vec![(resources().join(path), copy.clone())];
        while let Some((from, to)) = waiting.pop() {
            waiting.extend(copy_folder(&from, &to));
        }
        copy
    }

    fn copy_folder(from: &Path, to: &Path) -> Vec<(PathBuf, PathBuf)> {
        fs::create_dir_all(to).expect("writable");
        let (folders, files): (Vec<String>, Vec<String>) = entries(from)
            .into_iter()
            .partition(|name| from.join(name).is_dir());
        for name in files {
            fs::copy(from.join(&name), to.join(&name)).expect("writable");
        }
        folders
            .into_iter()
            .map(|name| (from.join(&name), to.join(&name)))
            .collect()
    }

    fn project_findings(rule: &Rule, path: &str) -> Vec<String> {
        let root = copied(path);
        let config = Config::load(&root).unwrap_or_else(|error| panic!("{path}: {error}"));
        let tree = Tree::new(&root, &config).unwrap_or_else(|error| panic!("{path}: {error}"));
        let files = tree
            .sources(&config)
            .unwrap_or_else(|error| panic!("{path}: {error}"));
        assert!(!files.is_empty(), "{path} has no Python file");
        unmatched_pattern(&config, &files).unwrap_or_else(|error| panic!("{path}: {error}"));
        let runner = Runner {
            root: &root,
            config: &config,
            rules: all(),
        };
        let report = runner.run(files, &tree).expect("the fixture is readable");
        let found = lines(rule, &report, true);
        fs::remove_dir_all(&root).expect("the copy is removable");
        found
    }

    fn project_differences(rule: &Rule, fixtures: &Fixtures) -> Vec<String> {
        let bad = fixtures
            .bad_projects
            .iter()
            .map(|path| (path, expected(path)));
        let ok = fixtures.ok_projects.iter().map(|path| (path, Vec::new()));
        bad.chain(ok)
            .filter_map(|(path, expected)| {
                let found = project_findings(rule, path);
                (found != expected)
                    .then(|| format!("{path}\n  expected {expected:#?}\n  found {found:#?}"))
            })
            .collect()
    }

    fn expected(path: &str) -> Vec<String> {
        let listed = resources().join(path).with_extension("txt");
        let text = fs::read_to_string(&listed)
            .unwrap_or_else(|error| panic!("{}: {error}", listed.display()));
        let lines: Vec<String> = text.lines().map(str::to_owned).collect();
        assert!(!lines.is_empty(), "{} is empty", listed.display());
        lines
    }

    fn differences(rule: &Rule, fixtures: &Fixtures, file_role: Role) -> Vec<String> {
        let bad = fixtures.bad.iter().map(|path| (path, expected(path)));
        let ok = fixtures.ok.iter().map(|path| (path, Vec::new()));
        bad.chain(ok)
            .filter_map(|(path, listed)| {
                let expected = if rule.exempt_roles.contains(&file_role) {
                    Vec::new()
                } else {
                    listed
                };
                let found = findings(rule, path, file_role);
                (found != expected).then(|| {
                    format!("{path} as {file_role:?}\n  expected {expected:#?}\n  found {found:#?}")
                })
            })
            .collect()
    }

    #[test]
    fn every_rule_has_a_bad_and_an_ok_fixture() {
        let found = by_rule();
        for rule in all()
            .iter()
            .filter(|rule| !matches!(rule.origin, Origin::Ruff(_)))
        {
            let fixtures = found.get(rule.name);
            assert!(
                fixtures.is_some_and(
                    |fixtures| !fixtures.bad.is_empty() || !fixtures.bad_projects.is_empty()
                ),
                "{} has no bad fixture",
                rule.name
            );
            assert!(
                fixtures.is_some_and(
                    |fixtures| !fixtures.ok.is_empty() || !fixtures.ok_projects.is_empty()
                ),
                "{} has no ok fixture",
                rule.name
            );
        }
    }

    #[test]
    fn every_rule_finds_what_its_fixtures_list() {
        let mut wrong = Vec::new();
        for (name, fixtures) in by_rule() {
            let rule = all()
                .iter()
                .find(|rule| rule.name == name)
                .unwrap_or_else(|| panic!("{name} has fixtures and no rule"));
            for file_role in ROLES {
                wrong.extend(differences(rule, &fixtures, file_role));
            }
            wrong.extend(project_differences(rule, &fixtures));
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
