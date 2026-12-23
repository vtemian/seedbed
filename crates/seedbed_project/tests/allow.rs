#[cfg(test)]
mod tests {
    use seedbed_project::{AllowEntry, Allowances, Config, ProjectError};

    const RULES: [&str; 2] = ["classes", "one-liner"];

    fn config(tables: &str) -> Config {
        Config::parse(&format!("[tool.seedbed]\nsource = [\"apps\"]\n{tables}")).expect("valid")
    }

    fn keys<'config>(entries: impl Iterator<Item = AllowEntry<'config>>) -> Vec<String> {
        entries
            .map(|entry| format!("{} {} {}", entry.rule, entry.path, entry.key))
            .collect()
    }

    #[test]
    fn an_entry_excuses_its_rule_path_and_name_only() {
        let config = config("[tool.seedbed.allow.classes]\n\"apps/a.py::A\" = \"adapter\"\n");
        let mut allowances = Allowances::new(&config, &RULES).expect("known");
        assert!(allowances.excuses("classes", "apps/a.py", "A"));
        assert!(allowances.excuses("classes", "apps/a.py", "A"));
        assert!(!allowances.excuses("classes", "apps/a.py", "B"));
        assert!(!allowances.excuses("classes", "apps/b.py", "A"));
        assert!(!allowances.excuses("one-liner", "apps/a.py", "A"));
        assert!(keys(allowances.unused()).is_empty());
        assert!(keys(allowances.without_reason()).is_empty());
    }

    #[test]
    fn an_entry_that_excused_nothing_is_unused() {
        let config = config(
            "[tool.seedbed.allow.classes]\n\"apps/a.py::A\" = \"x\"\n\"apps/gone.py::B\" = \"x\"\n\"loose\" = \"x\"\n",
        );
        let mut allowances = Allowances::new(&config, &RULES).expect("known");
        assert!(allowances.excuses("classes", "apps/a.py", "A"));
        assert_eq!(
            keys(allowances.unused()),
            [
                "classes apps/gone.py apps/gone.py::B",
                "classes loose loose"
            ]
        );
    }

    #[test]
    fn an_entry_with_a_blank_reason_still_excuses_and_is_listed() {
        let config = config(
            "[tool.seedbed.allow.classes]\n\"apps/a.py::A\" = \"\"\n\"apps/a.py::B\" = \" \\t\"\n\"apps/a.py::C\" = \"x\"\n",
        );
        let mut allowances = Allowances::new(&config, &RULES).expect("known");
        assert!(allowances.excuses("classes", "apps/a.py", "A"));
        assert_eq!(
            keys(allowances.without_reason()),
            [
                "classes apps/a.py apps/a.py::A",
                "classes apps/a.py apps/a.py::B"
            ]
        );
    }

    #[test]
    fn a_table_for_an_unknown_rule_is_an_error() {
        let config = config("[tool.seedbed.allow.clases]\n");
        let Err(error) = Allowances::new(&config, &RULES) else {
            panic!("the table is accepted");
        };
        assert_eq!(
            error,
            ProjectError::UnknownRule {
                rule: "clases".into()
            }
        );
        assert_eq!(
            error.to_string(),
            "pyproject.toml: [tool.seedbed.allow.clases]: no rule is named `clases`"
        );
    }
}
