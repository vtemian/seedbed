#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::{Path, PathBuf};

    use seedbed_project::{Config, Role, SourceFile};
    use seedbed_rules::{Rule, Runner, all};

    const ROLES: [Role; 4] = [Role::Production, Role::Test, Role::Script, Role::Migration];
    const SYNTAX_ERROR: &str = "syntax-error";

    #[derive(Default)]
    struct Fixtures {
        bad: Vec<String>,
        ok: Vec<String>,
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
            if is_numbered(name, "bad__", ".py") {
                found.bad.push(format!("{folder}/{name}"));
            } else if is_numbered(name, "ok__", ".py") {
                found.ok.push(format!("{folder}/{name}"));
            } else {
                let source = name.replace(".txt", ".py");
                assert!(
                    is_numbered(name, "bad__", ".txt") && names.contains(&source),
                    "{folder}/{name} is not a fixture"
                );
            }
        }
        found
    }

    fn by_rule() -> BTreeMap<String, Fixtures> {
        let mut found = BTreeMap::new();
        for group in entries(&resources()) {
            for rule in entries(&resources().join(&group)) {
                let fixtures = fixtures(&format!("{group}/{rule}"));
                let earlier = found.insert(rule.clone(), fixtures);
                assert!(earlier.is_none(), "{rule} has fixtures in two groups");
            }
        }
        found
    }

    fn findings(rule: &Rule, path: &str, file_role: Role) -> Vec<String> {
        let runner = Runner {
            root: &resources(),
            config: &Config::parse("[tool.seedbed]\nsource = [\".\"]\n").expect("valid"),
            rules: all(),
        };
        let file = SourceFile {
            path: path.to_owned(),
            role: file_role,
        };
        let report = runner.run(vec![file]).expect("the fixture is readable");
        report
            .diagnostics
            .iter()
            .filter(|found| found.rule == rule.name || found.rule == SYNTAX_ERROR)
            .map(|found| {
                let position = found.position;
                format!("{}:{}: {}", position.line, position.column, found.message)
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
        for rule in all() {
            let fixtures = found.get(rule.name);
            assert!(
                fixtures.is_some_and(|fixtures| !fixtures.bad.is_empty()),
                "{} has no bad fixture",
                rule.name
            );
            assert!(
                fixtures.is_some_and(|fixtures| !fixtures.ok.is_empty()),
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
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
