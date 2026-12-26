#[cfg(test)]
mod tests {
    use std::fs;
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};

    use seedbed_project::{
        Config, ProjectError, Role, SourceFile, SourceTree, Tree, discover, unmatched_pattern,
    };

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
                ("inner/.git/HEAD", ""),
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

    fn refused(folder: &Path, body: &str, unread: &str, why: &str) {
        let (folder, body) = (folder.to_path_buf(), body.to_owned());
        let expected = folder.join(unread);
        let (sent, received) = std::sync::mpsc::channel();
        std::thread::spawn(move || sent.send(found(&folder, &body)));
        let result = received
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("nothing blocks");
        let Err(ProjectError::Unreadable { path, reason }) = result else {
            panic!("{unread} is read: {result:?}");
        };
        assert_eq!(
            path,
            fs::canonicalize(expected.parent().expect("a parent"))
                .expect("present")
                .join(expected.file_name().expect("a name"))
        );
        assert!(reason.contains(why), "{reason}");
    }

    #[cfg(unix)]
    fn fifo(path: &Path) {
        let made = std::process::Command::new("mkfifo")
            .arg(path)
            .status()
            .expect("mkfifo runs");
        assert!(made.success());
    }

    #[cfg(unix)]
    #[test]
    fn an_ignore_file_that_is_a_link_or_not_a_regular_file_is_refused() {
        let folder = project(
            "linked_ignore",
            &[
                ("apps/web/x.py", ""),
                ("rules", "x.py\n"),
                (".git/HEAD", ""),
            ],
        );
        let body = "source = [\"apps\"]\n";
        for path in [".gitignore", "apps/.gitignore", "apps/web/.gitignore"] {
            std::os::unix::fs::symlink(folder.join("rules"), folder.join(path)).expect("linked");
            refused(&folder, body, path, "symbolic link");
            fs::remove_file(folder.join(path)).expect("removed");
            fifo(&folder.join(path));
            refused(&folder, body, path, "not a regular file");
            fs::remove_file(folder.join(path)).expect("removed");
            fs::create_dir(folder.join(path)).expect("made");
            refused(&folder, body, path, "not a regular file");
            fs::remove_dir(folder.join(path)).expect("removed");
        }
        assert_eq!(paths(&folder, body), ["apps/web/x.py"]);
    }

    #[test]
    fn the_gitignore_files_from_the_repository_root_down_count() {
        let folder = project(
            "repository",
            &[
                (".git", "gitdir: elsewhere\n"),
                (".gitignore", "*_local.py\n/service/gen/\n/apps/\nweb/\n"),
                ("service/.gitignore", "!kept_local.py\n"),
                ("service/apps/a.py", ""),
                ("service/apps/kept_local.py", ""),
                ("service/apps/dropped_local.py", ""),
                ("service/gen/x.py", ""),
                ("service/apps/gen/x.py", ""),
                ("service/apps/web/x.py", ""),
                ("service/inner/.gitignore", "!*_local.py\nweb_kept.py\n"),
                ("service/inner/apps/b_local.py", ""),
                ("service/inner/apps/web_kept.py", ""),
            ],
        );
        assert_eq!(
            paths(&folder.join("service"), "source = [\".\"]\n"),
            [
                "apps/a.py",
                "apps/gen/x.py",
                "apps/kept_local.py",
                "inner/apps/b_local.py",
            ]
        );
    }

    #[test]
    fn a_project_in_an_ignored_folder_of_its_repository_is_still_read() {
        let folder = project(
            "ignored_project",
            &[
                (".git/HEAD", ""),
                (".gitignore", "build/\n"),
                ("build/service/apps/a.py", ""),
                ("build/service/apps/build/b.py", ""),
            ],
        );
        assert_eq!(
            paths(&folder.join("build/service"), "source = [\"apps\"]\n"),
            ["apps/a.py"]
        );
    }

    #[test]
    fn outside_a_repository_nothing_above_the_project_counts() {
        let folder = std::env::temp_dir().join(format!("seedbed_outside_{}", std::process::id()));
        if folder.exists() {
            fs::remove_dir_all(&folder).expect("removed");
        }
        fs::create_dir_all(folder.join("inner/apps")).expect("made");
        fs::write(folder.join(".gitignore"), "*.py\n").expect("written");
        fs::write(folder.join("inner/apps/a.py"), "").expect("written");
        assert!(folder.ancestors().all(|above| !above.join(".git").exists()));
        assert_eq!(
            paths(&folder.join("inner"), "source = [\"apps\"]\n"),
            ["apps/a.py"]
        );
        fs::remove_dir_all(&folder).expect("removed");
    }

    #[test]
    fn braces_in_an_ignore_file_are_literal() {
        let folder = project(
            "braces",
            &[
                (
                    ".gitignore",
                    "{m,a}.py\nx{y/\n*{*\n[{]k.py\n[[:digit:]{]{n}.py\n\\{e}.py\n[x{.py\n",
                ),
                ("{m,a}.py", ""),
                ("m.py", ""),
                ("a.py", ""),
                ("x{y/z.py", ""),
                ("o{p.py", ""),
                ("{k.py", ""),
                ("1{n}.py", ""),
                ("{e}.py", ""),
                ("[x{.py", ""),
            ],
        );
        assert_eq!(paths(&folder, "source = [\".\"]\n"), ["a.py", "m.py"]);
    }

    #[test]
    fn braces_in_exclude_are_literal() {
        let folder = project(
            "exclude_braces",
            &[("{m,a}.py", ""), ("m.py", ""), ("x{y/z.py", "")],
        );
        assert_eq!(
            paths(
                &folder,
                "source = [\".\"]\nexclude = [\"{m,a}.py\", \"x{y/\"]\n"
            ),
            ["m.py"]
        );
    }

    #[test]
    fn a_git_folder_without_head_is_not_a_repository() {
        let folder = project(
            "empty_git",
            &[
                (".git/HEAD", ""),
                (".gitignore", "dropped.py\n"),
                ("service/.git/info/exclude", ""),
                ("service/apps/a.py", ""),
                ("service/apps/dropped.py", ""),
            ],
        );
        assert_eq!(
            paths(&folder.join("service"), "source = [\"apps\"]\n"),
            ["apps/a.py"]
        );
    }

    #[test]
    fn a_last_line_that_ends_in_a_carriage_return_loses_it() {
        let folder = project(
            "carriage_return",
            &[
                (".gitignore", "one.py\r\ntwo.py\r"),
                ("one.py", ""),
                ("two.py", ""),
                ("three.py", ""),
            ],
        );
        assert_eq!(paths(&folder, "source = [\".\"]\n"), ["three.py"]);
    }

    fn roles(folder: &Path, body: &str) -> Vec<(String, Role)> {
        found(folder, body)
            .expect("the project is readable")
            .into_iter()
            .map(|file| (file.path, file.role))
            .collect()
    }

    #[test]
    fn a_pattern_finds_the_files_it_covers_and_gives_their_role() {
        let folder = project(
            "patterns",
            &[
                ("apps/users/views.py", ""),
                ("apps/users/test_views.py", ""),
                ("apps/users/tests/helper.py", ""),
                ("apps/users/tests/data.txt", ""),
                ("other/test_top.py", ""),
                ("other/plain.py", ""),
            ],
        );
        let body = "source = [\"apps\"]\ntests = [\"apps/*/tests\", \"**/test_*.py\"]\n";
        let expected = [
            ("apps/users/test_views.py", Role::Test),
            ("apps/users/tests/helper.py", Role::Test),
            ("apps/users/views.py", Role::Production),
            ("other/test_top.py", Role::Test),
        ];
        let expected: Vec<(String, Role)> = expected
            .into_iter()
            .map(|(path, role)| (path.to_owned(), role))
            .collect();
        assert_eq!(roles(&folder, body), expected);
    }

    #[test]
    fn a_folder_that_cannot_lead_to_a_pattern_is_not_walked() {
        let folder = project(
            "pattern_pruned",
            &[("packages/a/src/x.py", ""), ("packages/a/docs/x.py", "")],
        );
        fs::create_dir_all(folder.join("unrelated/.gitignore")).expect("made");
        fs::create_dir_all(folder.join("packages/a/docs/.gitignore")).expect("made");
        assert_eq!(
            paths(&folder, "source = [\"packages/*/src\"]\n"),
            ["packages/a/src/x.py"]
        );
    }

    #[test]
    fn a_hidden_folder_is_entered_only_when_a_plain_segment_names_it() {
        let folder = project(
            "pattern_hidden",
            &[
                (".venv/lib/test_a.py", ""),
                (".github/scripts/test_b.py", ""),
                (".github/other/test_c.py", ""),
                ("apps/.cache/test_d.py", ""),
                ("apps/.test_e.py", ""),
                ("apps/test_f.py", ""),
                (".gen/a/tests/x.py", ""),
            ],
        );
        assert_eq!(
            paths(&folder, "tests = [\"**/test_*.py\"]\n"),
            ["apps/test_f.py"]
        );
        assert_eq!(
            paths(
                &folder,
                "tests = [\"**/test_*.py\"]\nscripts = [\".github/scripts\", \".gen/*/tests\"]\n"
            ),
            [
                ".gen/a/tests/x.py",
                ".github/scripts/test_b.py",
                "apps/test_f.py"
            ]
        );
        assert!(found(&folder, "tests = [\"*/lib\"]\n").is_ok_and(|files| files.is_empty()));
    }

    #[test]
    fn a_pattern_respects_gitignore_and_exclude() {
        let folder = project(
            "pattern_ignored",
            &[
                (".gitignore", "build/\n"),
                ("build/test_a.py", ""),
                ("vendor/test_b.py", ""),
                ("apps/test_c.py", ""),
            ],
        );
        assert_eq!(
            paths(
                &folder,
                "tests = [\"**/test_*.py\"]\nexclude = [\"vendor\"]\n"
            ),
            ["apps/test_c.py"]
        );
    }

    #[test]
    fn a_pattern_that_covers_no_python_file_is_named() {
        let folder = project(
            "pattern_unmatched",
            &[("apps/x.py", ""), ("apps/web/tests/notes.txt", "")],
        );
        let body = "[tool.seedbed]\nsource = [\"apps\"]\ntests = [\"apps/*/tests\"]\n";
        let config = Config::parse(body).expect("valid");
        let files = discover(&folder, &config).expect("the walk itself succeeds");
        assert_eq!(
            unmatched_pattern(&config, &files),
            Err(ProjectError::UnmatchedPattern {
                pattern: "apps/*/tests".into()
            })
        );
        fs::write(folder.join("apps/web/tests/a.py"), "").expect("written");
        let files = discover(&folder, &config).expect("readable");
        assert_eq!(unmatched_pattern(&config, &files), Ok(()));
    }

    #[test]
    fn an_owner_or_within_entry_that_covers_no_python_file_is_an_error() {
        let folder = project("owner_entries", &[("apps/a.py", "")]);
        let row = |owners: &str, within: &str| {
            format!(
                "[tool.seedbed]\nsource = [\"apps\"]\n[[tool.seedbed.owned]]\nkind = \"identifier\"\nvalue = \"v\"\nowners = [\"{owners}\"]\n{within}"
            )
        };
        let checked = |body: &str| {
            let config = Config::parse(body).expect("valid");
            let files = discover(&folder, &config).expect("readable");
            unmatched_pattern(&config, &files)
        };
        assert_eq!(checked(&row("apps/a.py", "within = [\"apps\"]\n")), Ok(()));
        assert_eq!(
            checked(&row("apps/b.py", "")),
            Err(ProjectError::UncoveredEntry {
                key: "owners",
                path: "apps/b.py".into()
            })
        );
        assert_eq!(
            checked(&row("apps/a.py", "within = [\"**/features\"]\n")),
            Err(ProjectError::UncoveredEntry {
                key: "within",
                path: "**/features".into()
            })
        );
    }

    #[test]
    fn exclude_reads_the_patterns_as_gitignore_does() {
        let folder = project(
            "exclude_patterns",
            &[
                ("apps/a/tests/x.py", ""),
                ("b/apps/a/tests/x.py", ""),
                ("apps/a/test_y.py", ""),
                ("apps/a/keep.py", ""),
                ("test_z.py", ""),
            ],
        );
        assert_eq!(
            paths(
                &folder,
                "source = [\".\"]\nexclude = [\"apps/*/tests\", \"**/test_*.py\"]\n"
            ),
            ["apps/a/keep.py", "b/apps/a/tests/x.py"]
        );
        assert_eq!(
            paths(
                &folder,
                "source = [\".\"]\nexclude = [\"tests\", \"test_*.py\"]\n"
            ),
            ["apps/a/keep.py"]
        );
        assert_eq!(
            paths(&folder, "source = [\".\"]\nexclude = [\"**/tests/**\"]\n"),
            ["apps/a/keep.py", "apps/a/test_y.py", "test_z.py"]
        );
    }

    #[test]
    fn lists_every_file_that_is_not_ignored_excluded_or_hidden() {
        let folder = project(
            "documents",
            &[
                ("AGENTS.md", ""),
                (".gitignore", "built/\n"),
                ("built/AGENTS.md", ""),
                ("vendor/AGENTS.md", ""),
                (".hidden/AGENTS.md", ""),
                ("apps/x/CLAUDE.md", ""),
                ("apps/x/a.py", ""),
            ],
        );
        let config = Config::parse("[tool.seedbed]\nsource = [\"apps\"]\nexclude = [\"vendor\"]\n")
            .expect("valid");
        let tree = Tree::new(&folder, &config).expect("readable");
        assert_eq!(
            tree.listed("").files,
            ["AGENTS.md", "apps/x/CLAUDE.md", "apps/x/a.py"]
        );
        assert_eq!(
            tree.listed("apps").files,
            ["apps/x/CLAUDE.md", "apps/x/a.py"]
        );
        assert!(tree.listed("absent").files.is_empty());
    }

    #[test]
    fn a_source_tree_opens_no_folder_outside_the_roots_and_a_tree_opens_every_shown_one() {
        let folder = project(
            "source_tree",
            &[
                ("src/pkg/a.py", ""),
                ("data/deep/b.md", ""),
                ("docs/c.py", ""),
            ],
        );
        let config = Config::parse("[tool.seedbed]\nsource = [\"src\"]\n").expect("valid");
        let sources = SourceTree::new(&folder, &config).expect("readable");
        let mut folders: Vec<_> = sources.folders().collect();
        folders.sort_unstable();
        assert_eq!(folders, ["src", "src/pkg"].map(Path::new));
        let files = sources.sources(&config).expect("readable");
        let paths: Vec<_> = files.iter().map(|file| file.path.as_str()).collect();
        assert_eq!(paths, ["src/pkg/a.py"]);
        let tree = Tree::new(&folder, &config).expect("readable");
        assert_eq!(tree.sources(&config), Ok(files));
        let shown = ["data/deep/b.md", "docs/c.py", "src/pkg/a.py"];
        assert_eq!(tree.listed("").files, shown);
    }

    #[test]
    fn one_tree_serves_the_hidden_roots_and_the_shown_files_outside_them() {
        let folder = project(
            "one_tree",
            &[
                (".jobs/a.py", ""),
                (".cache/b.py", ""),
                ("docs/c.py", ""),
                ("docs/d.md", ""),
            ],
        );
        let config = Config::parse("[tool.seedbed]\nsource = [\".jobs\"]\n").expect("valid");
        let tree = Tree::new(&folder, &config).expect("readable");
        let sources = tree.sources(&config).expect("readable");
        let paths: Vec<_> = sources.iter().map(|file| file.path.as_str()).collect();
        assert_eq!(paths, [".jobs/a.py"]);
        assert_eq!(tree.listed("").files, ["docs/c.py", "docs/d.md"]);
    }

    #[cfg(unix)]
    #[test]
    fn an_unreadable_folder_outside_the_roots_is_listed_and_does_not_stop_the_run() {
        let folder = project("unreadable_outside", &[("src/a.py", ""), ("data/b.md", "")]);
        let mode =
            |bits| fs::set_permissions(folder.join("data"), fs::Permissions::from_mode(bits));
        let config = |root| {
            Config::parse(&format!("[tool.seedbed]\nsource = [\"{root}\"]\n")).expect("valid")
        };
        mode(0o000).expect("the mode changes");
        let tree = Tree::new(&folder, &config("src")).expect("the project folder is readable");
        let refused = Tree::new(&folder, &config(".")).and_then(|tree| tree.sources(&config(".")));
        mode(0o755).expect("the mode changes");
        assert_eq!(tree.sources(&config("src")).map(|files| files.len()), Ok(1));
        assert!(refused.is_err());
        let listing = tree.listed("");
        assert_eq!(listing.files, ["src/a.py"]);
        let folders: Vec<_> = listing
            .unreadable
            .iter()
            .map(|(at, _)| at.as_str())
            .collect();
        assert_eq!(folders, ["data"]);
        assert!(tree.listed("src").unreadable.is_empty());
    }

    #[test]
    fn templates_are_the_html_files_of_a_templates_folder_under_the_roots() {
        let folder = project(
            "templates_layout",
            &[
                (".gitignore", "built/\n"),
                ("apps/web/views.py", ""),
                ("apps/web/templates/web/b.html", ""),
                ("apps/web/templates/web/notes.txt", ""),
                ("apps/web/pages/c.html", ""),
                ("apps/web/templates.html", ""),
                ("apps/web/built/templates/d.html", ""),
                ("apps/legacy/templates/e.html", ""),
                ("apps/.cache/templates/f.html", ""),
                ("templates/a.html", ""),
                ("templates/deep/er/g.html", ""),
                ("other/templates/h.html", ""),
            ],
        );
        let body = "[tool.seedbed]\nsource = [\"apps\"]\nexclude = [\"legacy\"]\n";
        let config = Config::parse(body).expect("valid");
        assert_eq!(
            Tree::new(&folder, &config)
                .and_then(|tree| tree.templates(&config))
                .expect("readable"),
            [
                "apps/web/templates/web/b.html",
                "templates/a.html",
                "templates/deep/er/g.html",
            ]
        );
    }
}
