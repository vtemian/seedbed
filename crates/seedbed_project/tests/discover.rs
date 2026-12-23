#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use seedbed_project::{Config, ProjectError, Role, SourceFile, discover};

    fn resource(name: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("resources")
            .join(name)
    }

    fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        if folder.exists() {
            fs::remove_dir_all(&folder).expect("the old project is removed");
        }
        for (path, text) in files {
            let path = folder.join(path);
            fs::create_dir_all(path.parent().expect("a parent")).expect("the folder is made");
            fs::write(path, text).expect("the file is written");
        }
        folder
    }

    fn found(folder: &Path, body: &str) -> Result<Vec<SourceFile>, ProjectError> {
        let config = Config::parse(&format!("[tool.seedbed]\n{body}"))?;
        discover(folder, &config)
    }

    fn paths(folder: &Path, body: &str) -> Vec<String> {
        found(folder, body)
            .expect("the project is readable")
            .into_iter()
            .map(|file| file.path)
            .collect()
    }

    #[test]
    fn walks_only_the_roots_in_sorted_order_with_roles() {
        let folder = resource("apps_layout");
        let config = Config::load(&folder).expect("valid");
        let files = discover(&folder, &config).expect("the project is readable");
        let expected = [
            ("apps/__init__.py", Role::Production),
            ("apps/stories/__init__.py", Role::Production),
            ("apps/stories/migrations/0001_initial.py", Role::Migration),
            ("apps/stories/migrations/__init__.py", Role::Migration),
            ("apps/stories/models.py", Role::Production),
            ("apps/stories/tests/test_models.py", Role::Test),
            (
                "assets/studio/tools/generators/__init__.py",
                Role::Production,
            ),
            ("assets/studio/tools/generators/mesh.py", Role::Production),
            ("manage.py", Role::Script),
            ("typings/allauth/views.pyi", Role::Production),
            ("typings/environ.pyi", Role::Production),
        ];
        let expected: Vec<SourceFile> = expected
            .into_iter()
            .map(|(path, role)| SourceFile {
                path: path.to_owned(),
                role,
            })
            .collect();
        assert_eq!(files, expected);
    }

    #[test]
    fn exclude_drops_a_folder_at_any_depth_or_an_anchored_path() {
        let folder = project(
            "exclude",
            &[
                ("a/vendor/x.py", ""),
                ("a/gen/x.py", ""),
                ("b/gen/x.py", ""),
                ("b/kept.py", ""),
                ("b/notes.txt", ""),
            ],
        );
        assert_eq!(
            paths(
                &folder,
                "source = [\".\"]\nexclude = [\"vendor\", \"a/gen\"]\n"
            ),
            ["b/gen/x.py", "b/kept.py"]
        );
    }

    #[test]
    fn exclude_reads_a_leading_dot_slash_as_the_project_folder() {
        let folder = project(
            "exclude_dot_slash",
            &[
                ("vendor/x.py", ""),
                ("a/vendor/x.py", ""),
                ("a/gen/x.py", ""),
                ("b/a/gen/x.py", ""),
            ],
        );
        assert_eq!(
            paths(
                &folder,
                "source = [\".\"]\nexclude = [\"./vendor\", \"./a/gen\"]\n"
            ),
            ["a/vendor/x.py", "b/a/gen/x.py"]
        );
    }

    #[test]
    fn gitignore_counts_without_a_git_folder_and_at_every_level() {
        let folder = project(
            "gitignore",
            &[
                (".gitignore", "/data/\n*_local.py\n"),
                ("data/x.py", ""),
                ("apps/data/x.py", ""),
                ("apps/settings_local.py", ""),
                ("apps/web/.gitignore", "dist/\n!kept_local.py\n"),
                ("apps/web/dist/x.py", ""),
                ("apps/web/kept_local.py", ""),
            ],
        );
        assert_eq!(
            paths(&folder, "source = [\"apps\"]\n"),
            ["apps/data/x.py", "apps/web/kept_local.py"]
        );
    }

    #[test]
    fn only_the_gitignore_files_of_the_project_count() {
        let folder = project(
            "outer",
            &[
                (".gitignore", "*.py\n"),
                ("inner/.git/info/exclude", "excluded.py\n"),
                ("inner/.ignore", "ignored.py\n"),
                ("inner/apps/excluded.py", ""),
                ("inner/apps/ignored.py", ""),
            ],
        );
        assert_eq!(
            paths(&folder.join("inner"), "source = [\"apps\"]\n"),
            ["apps/excluded.py", "apps/ignored.py"]
        );
    }

    #[test]
    fn hidden_folders_are_skipped_unless_a_root_names_them() {
        let folder = project(
            "hidden",
            &[
                (".venv/lib/x.py", ""),
                (".github/scripts/x.py", ""),
                (".github/other/x.py", ""),
                ("apps/.cache/x.py", ""),
                ("apps/x.py", ""),
            ],
        );
        assert_eq!(paths(&folder, "source = [\".\"]\n"), ["apps/x.py"]);
        assert_eq!(
            paths(&folder, "scripts = [\".github/scripts\"]\n"),
            [".github/scripts/x.py"]
        );
    }

    #[test]
    fn a_root_that_does_not_exist_is_an_error() {
        let folder = project("missing", &[("apps/x.py", ""), ("notes.txt", "")]);
        assert_eq!(
            found(&folder, "source = [\"apps\", \"hub\"]\n"),
            Err(ProjectError::MissingRoot { root: "hub".into() })
        );
        assert_eq!(
            found(&folder, "source = [\"notes.txt\"]\n"),
            Err(ProjectError::RootNotPython {
                root: "notes.txt".into()
            })
        );
    }

    #[test]
    fn a_root_the_walk_never_reaches_is_an_error() {
        let folder = project("skipped", &[(".gitignore", "var/\n"), ("var/gen/x.py", "")]);
        let skipped = Err(ProjectError::SkippedRoot {
            root: "var/gen".into(),
        });
        assert_eq!(found(&folder, "source = [\"var/gen\"]\n"), skipped);
        fs::remove_file(folder.join(".gitignore")).expect("removed");
        assert_eq!(paths(&folder, "source = [\"var/gen\"]\n"), ["var/gen/x.py"]);
        assert_eq!(
            found(&folder, "source = [\"var/gen\"]\nexclude = [\"gen\"]\n"),
            skipped
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_symbolic_link_is_not_followed() {
        let folder = project("link", &[("apps/x.py", "")]);
        std::os::unix::fs::symlink(folder.join("apps"), folder.join("linked")).expect("linked");
        std::os::unix::fs::symlink("x.py", folder.join("apps/y.py")).expect("linked");
        assert_eq!(paths(&folder, "source = [\".\"]\n"), ["apps/x.py"]);
        assert_eq!(
            found(&folder, "source = [\"linked\"]\n"),
            Err(ProjectError::SkippedRoot {
                root: "linked".into()
            })
        );
    }

    #[cfg(unix)]
    #[test]
    fn the_project_folder_may_itself_be_a_symbolic_link() {
        let folder = project("target_of_link", &[("apps/x.py", "")]);
        let link = folder.with_file_name("link_to_project");
        if link.is_symlink() {
            fs::remove_file(&link).expect("the old link is removed");
        }
        std::os::unix::fs::symlink(&folder, &link).expect("linked");
        assert_eq!(paths(&link, "source = [\".\"]\n"), ["apps/x.py"]);
    }
}
