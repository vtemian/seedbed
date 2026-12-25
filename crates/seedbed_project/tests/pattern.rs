#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::time::{Duration, Instant};

    use seedbed_project::{Config, PathPattern};

    fn pattern(entry: &str) -> PathPattern {
        PathPattern::new(entry).unwrap_or_else(|| panic!("{entry} is refused"))
    }

    fn covered<'path>(entry: &str, paths: &[&'path str]) -> Vec<&'path str> {
        let pattern = pattern(entry);
        paths
            .iter()
            .copied()
            .filter(|path| pattern.covers(path))
            .collect()
    }

    #[test]
    fn a_path_covers_itself_and_what_is_under_it() {
        assert_eq!(
            covered(
                "src/backend/kernel",
                &[
                    "src/backend/kernel",
                    "src/backend/kernel/data/db.py",
                    "src/backend/kernel.py",
                    "src/backend/kernels/a.py",
                    "a/src/backend/kernel/a.py",
                ]
            ),
            ["src/backend/kernel", "src/backend/kernel/data/db.py"]
        );
        assert_eq!(covered(".", &["a.py", "a/b.py"]), ["a.py", "a/b.py"]);
    }

    #[test]
    fn a_star_and_a_question_mark_stay_inside_one_segment() {
        assert_eq!(
            covered(
                "apps/*/tests",
                &[
                    "apps/users/tests",
                    "apps/users/tests/deep/test_a.py",
                    "apps/tests/a.py",
                    "apps/a/b/tests/a.py",
                    "other/apps/users/tests/a.py",
                ]
            ),
            ["apps/users/tests", "apps/users/tests/deep/test_a.py"]
        );
        assert_eq!(
            covered("v?/*.py", &["v1/a.py", "v/a.py", "v12/a.py", "v1/b/a.py"]),
            ["v1/a.py"]
        );
        assert_eq!(covered("ta?.py", &["taț.py", "ta.py"]), ["taț.py"]);
        assert_eq!(
            covered("*a*b*", &["ab", "xxaxxbxx", "ba", "a/b"]),
            ["ab", "xxaxxbxx"]
        );
    }

    #[test]
    fn a_double_star_segment_matches_zero_or_more_segments() {
        assert_eq!(
            covered(
                "**/test_*.py",
                &[
                    "test_a.py",
                    "apps/users/test_views.py",
                    "apps/users/views.py",
                    "apps/test_/views.py",
                    "apps/atest_a.py",
                ]
            ),
            ["test_a.py", "apps/users/test_views.py"]
        );
        assert_eq!(
            covered(
                "**/migrations/**",
                &[
                    "migrations/0001.py",
                    "a/b/migrations/old/0001.py",
                    "a/migrations.py",
                ]
            ),
            ["migrations/0001.py", "a/b/migrations/old/0001.py"]
        );
        assert_eq!(
            covered("a/**/z.py", &["a/z.py", "a/b/c/z.py", "z.py", "b/a/z.py"]),
            ["a/z.py", "a/b/c/z.py"]
        );
    }

    #[test]
    fn many_double_stars_do_not_backtrack_exponentially() {
        let entry = "**/a/".repeat(40) + "b";
        let pattern = pattern(&entry);
        let path = "a/".repeat(400) + "c";
        let started = Instant::now();
        assert!(!pattern.covers(&path));
        let name = "a".repeat(4000) + "c";
        assert!(!pattern_of_stars().covers(&name));
        assert!(started.elapsed() < Duration::from_secs(5));
    }

    fn pattern_of_stars() -> PathPattern {
        pattern(&("*a".repeat(40) + "*b"))
    }

    #[test]
    fn an_entry_is_normalised_and_an_unusable_one_is_refused() {
        assert_eq!(pattern("./apps/*/tests/").as_str(), "apps/*/tests");
        assert_eq!(pattern("./").as_str(), ".");
        assert!(pattern("apps/*").is_pattern());
        assert!(!pattern("apps").is_pattern());
        for entry in [
            "",
            "/apps",
            "/apps/*",
            "../apps",
            "apps/../*",
            "apps**",
            "a/**b/c",
            "a/***/c",
            "apps/[ab]*",
            "apps\\*",
        ] {
            assert!(PathPattern::new(entry).is_none(), "{entry}");
        }
        assert!(PathPattern::new("apps/[ab]").is_some());
    }

    #[test]
    fn the_config_refuses_an_unusable_entry_and_names_it() {
        for key in ["source", "tests", "scripts"] {
            let text = format!("[tool.seedbed]\n{key} = [\"apps**\"]\n");
            let refusal = Config::parse(&text).expect_err("refused").to_string();
            assert!(refusal.contains("`apps**`"), "{refusal}");
        }
        for key in ["sql", "processes", "shared"] {
            let mut text = "[tool.seedbed]\nsource = [\"a\"]\n".to_owned();
            writeln!(text, "[tool.seedbed.owners]\n{key} = [\"[x]/*\"]").expect("written");
            let refusal = Config::parse(&text).expect_err("refused").to_string();
            assert!(refusal.contains("`[x]/*`"), "{refusal}");
        }
    }

    #[test]
    fn owners_are_tested_with_the_same_matcher() {
        let config = Config::parse(
            "[tool.seedbed]\nsource = [\"src\"]\n[tool.seedbed.owners]\n\
             sql = [\"src/backend/db.py\", \"**/migrations/**\"]\n\
             shared = [\"src/backend/kernel\"]\n",
        )
        .expect("valid");
        let owns = |entries: &[PathPattern], path: &str| entries.iter().any(|one| one.covers(path));
        assert!(owns(&config.owners.sql, "src/backend/db.py"));
        assert!(owns(
            &config.owners.sql,
            "src/backend/app/migrations/0001.py"
        ));
        assert!(!owns(&config.owners.sql, "src/backend/db_other.py"));
        assert!(owns(&config.owners.shared, "src/backend/kernel/a/b.py"));
        assert!(!owns(&config.owners.shared, "src/backend/kernel_b.py"));
    }

    #[test]
    fn an_entry_says_how_deep_it_names_a_path() {
        let depth = |entry: &str, path: &str| pattern(entry).deepest_named_depth(path);
        assert_eq!(depth("src/backend", "src/backend/features/a.py"), Some(2));
        assert_eq!(depth("apps/**", "apps/shop/cart.py"), Some(1));
        assert_eq!(depth("packages/*/src", "packages/a/src/b.py"), Some(3));
        assert_eq!(depth("manage.py", "manage.py"), Some(1));
        assert_eq!(depth(".", "a/b.py"), Some(0));
        assert_eq!(depth("apps", "tools/a.py"), None);
    }
}
