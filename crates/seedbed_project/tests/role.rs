#[cfg(test)]
mod tests {
    use seedbed_project::{Config, Role};

    fn config(body: &str) -> Config {
        Config::parse(&format!("[tool.seedbed]\n{body}")).expect("the config is valid")
    }

    #[test]
    fn each_root_gives_its_role() {
        let config = config(
            "source = [\"src/backend\"]\ntests = [\"tests\"]\nscripts = [\"tools\", \"manage.py\"]\n",
        );
        assert_eq!(
            Role::of(&config, "src/backend/main.py"),
            Some(Role::Production)
        );
        assert_eq!(Role::of(&config, "tests/test_main.py"), Some(Role::Test));
        assert_eq!(Role::of(&config, "tools/scan.py"), Some(Role::Script));
        assert_eq!(Role::of(&config, "manage.py"), Some(Role::Script));
    }

    #[test]
    fn a_file_outside_every_root_has_no_role() {
        let config = config("source = [\"apps\"]\n");
        assert_eq!(Role::of(&config, "apps/models.py"), Some(Role::Production));
        assert_eq!(Role::of(&config, "apps_old/models.py"), None);
        assert_eq!(Role::of(&config, "hub/migrations/0001.py"), None);
    }

    #[test]
    fn the_deepest_root_decides_whatever_the_order() {
        let config = config(
            "source = [\".\", \"apps/web/tests/site\"]\ntests = [\"apps/web/tests\", \"t\"]\n",
        );
        assert_eq!(
            Role::of(&config, "apps/web/urls.py"),
            Some(Role::Production)
        );
        assert_eq!(
            Role::of(&config, "apps/web/tests/test_urls.py"),
            Some(Role::Test)
        );
        assert_eq!(
            Role::of(&config, "apps/web/tests/site/urls.py"),
            Some(Role::Production)
        );
        assert_eq!(Role::of(&config, "t/test_one.py"), Some(Role::Test));
    }

    #[test]
    fn a_file_under_a_migrations_folder_is_a_migration() {
        let config = config("source = [\"apps\"]\ntests = [\"tests\"]\n");
        assert_eq!(
            Role::of(&config, "apps/web/migrations/0001_initial.py"),
            Some(Role::Migration)
        );
        assert_eq!(
            Role::of(&config, "tests/migrations/old/test_0001.py"),
            Some(Role::Migration)
        );
        assert_eq!(
            Role::of(&config, "apps/web/migrations.py"),
            Some(Role::Production)
        );
    }

    fn role(config: &Config, path: &str) -> Option<Role> {
        Role::of(config, path)
    }

    #[test]
    fn a_pattern_gives_its_role_at_the_depth_it_matches() {
        let config = config("source = [\"apps\"]\ntests = [\"apps/*/tests\", \"**/test_*.py\"]\n");
        for path in [
            "apps/users/tests/helper.py",
            "apps/users/test_views.py",
            "apps/test_top.py",
        ] {
            assert_eq!(role(&config, path), Some(Role::Test), "{path}");
        }
        assert_eq!(role(&config, "apps/users/views.py"), Some(Role::Production));
        assert_eq!(role(&config, "hub/test_a.py"), Some(Role::Test));
        assert_eq!(role(&config, "hub/views.py"), None);
        assert_eq!(
            role(&config, "apps/users/migrations/test_0001.py"),
            Some(Role::Migration)
        );
    }

    #[test]
    fn the_deeper_match_wins_over_a_plain_path() {
        let config = config("source = [\"apps/users/tests/site\"]\ntests = [\"apps/*/tests\"]\n");
        assert_eq!(
            role(&config, "apps/users/tests/site/a.py"),
            Some(Role::Production)
        );
        assert_eq!(role(&config, "apps/users/tests/a.py"), Some(Role::Test));
    }

    #[test]
    fn at_equal_depth_a_plain_path_beats_a_pattern() {
        let config = config("source = [\"apps/users/tests\"]\ntests = [\"apps/*/tests\"]\n");
        assert_eq!(
            role(&config, "apps/users/tests/a.py"),
            Some(Role::Production)
        );
        assert_eq!(role(&config, "apps/jobs/tests/a.py"), Some(Role::Test));
    }

    #[test]
    fn at_equal_depth_test_beats_script_beats_production() {
        let config = config(
            "source = [\"a/*\", \"b/*\"]\nscripts = [\"a/?\", \"b/?\"]\ntests = [\"a/x*\"]\n",
        );
        assert_eq!(role(&config, "a/x"), Some(Role::Test));
        assert_eq!(role(&config, "b/x"), Some(Role::Script));
        assert_eq!(role(&config, "b/long"), Some(Role::Production));
    }

    #[test]
    fn trailing_double_stars_add_no_depth() {
        for (source, tests, path) in [
            ("apps/**", "apps/*/tests", "apps/a/tests/x.py"),
            ("src/**", "src/p/tests", "src/p/tests/x.py"),
            ("**", "**/tests", "p/tests/x.py"),
            ("apps/**/**", "apps/*/tests", "apps/a/tests/x.py"),
        ] {
            let config = config(&format!("source = [\"{source}\"]\ntests = [\"{tests}\"]\n"));
            assert_eq!(role(&config, path), Some(Role::Test), "{source} {path}");
        }
        let config = config("source = [\"apps/**\", \"**\"]\ntests = [\"apps/*/tests\"]\n");
        assert_eq!(role(&config, "apps/a/views.py"), Some(Role::Production));
        assert_eq!(role(&config, "manage.py"), Some(Role::Production));
    }

    #[test]
    fn an_entry_with_trailing_double_stars_is_still_a_pattern_at_equal_depth() {
        let plain_source = config("source = [\"apps\"]\ntests = [\"apps/**\"]\n");
        assert_eq!(role(&plain_source, "apps/a.py"), Some(Role::Production));
        let plain_tests = config("source = [\"apps/**\"]\ntests = [\"apps\"]\n");
        assert_eq!(role(&plain_tests, "apps/a.py"), Some(Role::Test));
    }
}
