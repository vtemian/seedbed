#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::Path;

    use seedbed_rules::{Origin, all};

    fn sources(folder: &Path) -> Vec<String> {
        let mut found = Vec::new();
        for entry in fs::read_dir(folder).expect("the folder is readable") {
            let path = entry.expect("the entry is readable").path();
            if path.is_dir() {
                found.extend(sources(&path));
            } else {
                found.push(fs::read_to_string(&path).expect("the source is readable"));
            }
        }
        found
    }

    fn declared_name(declaration: &str) -> String {
        let name = declaration
            .trim_start()
            .strip_prefix("Rule {")
            .and_then(|fields| fields.trim_start().strip_prefix("name: \""))
            .and_then(|name| name.split_once('"'));
        let Some((name, _)) = name else {
            panic!("a rule is not declared as `Rule {{ name: \"..\"`");
        };
        name.to_owned()
    }

    fn declared() -> Vec<String> {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut names: Vec<String> = sources(&folder)
            .iter()
            .flat_map(|source| source.split(": Rule =").skip(1).map(declared_name))
            .collect();
        names.sort_unstable();
        names
    }

    fn is_kebab_case(name: &str) -> bool {
        name.starts_with(|first: char| first.is_ascii_lowercase())
            && name.split('-').all(|word| {
                !word.is_empty()
                    && word
                        .bytes()
                        .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit())
            })
    }

    #[test]
    fn every_declared_rule_is_registered() {
        let mut registered: Vec<&str> = all().iter().map(|rule| rule.name).collect();
        registered.sort_unstable();
        assert_eq!(declared(), registered);
    }

    #[test]
    fn names_are_unique_and_kebab_case() {
        let mut seen = BTreeSet::new();
        for rule in all() {
            assert!(is_kebab_case(rule.name), "{} is not kebab-case", rule.name);
            assert!(seen.insert(rule.name), "{} is used twice", rule.name);
        }
    }

    #[test]
    fn ruff_codes_are_unique() {
        let mut seen = BTreeSet::new();
        for rule in all() {
            if let Origin::Ruff(code) = rule.origin {
                assert!(seen.insert(code), "{code} is used twice");
            }
        }
    }
}
