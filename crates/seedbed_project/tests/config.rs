#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::path::Path;

    use seedbed_project::{
        Config, ContractKind, ModuleExpression, OwnedKind, ProjectError, PythonVersion,
    };

    fn resources() -> &'static Path {
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/resources"))
    }

    fn refusal(text: &str) -> String {
        Config::parse(text)
            .expect_err("the config is refused")
            .to_string()
    }

    fn seedbed(body: &str) -> String {
        format!("[tool.seedbed]\nsource = [\"apps\"]\n{body}")
    }

    fn target(requires: &str) -> Option<PythonVersion> {
        let text = seedbed("") + &format!("[project]\nrequires-python = \"{requires}\"\n");
        Config::parse(&text).expect("the config is valid").target
    }

    #[test]
    fn reads_the_roots_owners_and_target_version() {
        let config = Config::load(&resources().join("backend_layout")).expect("valid");
        assert_eq!(config.source, ["src/backend"]);
        assert_eq!(config.tests, ["tests"]);
        assert_eq!(config.scripts, ["scripts", "tools"]);
        assert_eq!(config.exclude, ["vendor"]);
        assert_eq!(
            config.owners.sql,
            ["src/backend/kernel/data/db.py", "**/migrations/**"]
        );
        assert_eq!(
            config.owners.processes,
            ["src/backend/kernel/tools/shell.py"]
        );
        assert_eq!(
            config.owners.shared,
            ["src/backend/kernel", "src/backend/job"]
        );
        assert_eq!(
            config.target,
            Some(PythonVersion {
                major: 3,
                minor: 14
            })
        );
    }

    #[test]
    fn reads_the_settings_accessor() {
        let text = seedbed("settings = \"django.conf.settings\"\n");
        let config = Config::parse(&text).expect("the config is valid");
        assert_eq!(config.settings.as_deref(), Some("django.conf.settings"));
        let without = Config::parse(&seedbed("")).expect("the config is valid");
        assert_eq!(without.settings, None);
    }

    #[test]
    fn refuses_a_settings_accessor_that_is_not_a_dotted_name() {
        for value in [
            "",
            "django..settings",
            ".settings",
            "settings()",
            "a b",
            "1x",
        ] {
            let text = seedbed(&format!("settings = \"{value}\"\n"));
            assert_eq!(
                refusal(&text),
                format!(
                    "pyproject.toml:3: `{value}` for `settings` in [tool.seedbed] \
                     is not a dotted Python name"
                )
            );
        }
    }

    #[test]
    fn reads_the_record_names_and_the_dotted_names() {
        let config = Config::parse(&seedbed(concat!(
            "records = [\"job\", \"jobs\"]\n",
            "config_class = \"app.config.Config\"\n",
            "stripped_env = \"app.shell.STRIPPED_ENV\"\n",
        )))
        .expect("valid");
        assert_eq!(config.records, ["job", "jobs"]);
        assert_eq!(config.config_class.as_deref(), Some("app.config.Config"));
        assert_eq!(
            config.stripped_env.as_deref(),
            Some("app.shell.STRIPPED_ENV")
        );
        let empty = Config::parse(&seedbed("")).expect("valid");
        assert!(empty.records.is_empty());
        assert_eq!(empty.config_class, None);
        assert_eq!(empty.stripped_env, None);
    }

    #[test]
    fn a_record_name_or_dotted_name_that_is_not_one_is_refused() {
        for (body, key, value) in [
            ("records = [\"a.b\"]\n", "records", "a.b"),
            ("records = [\"\"]\n", "records", ""),
            ("records = [\"1job\"]\n", "records", "1job"),
            (
                "config_class = \"app..Config\"\n",
                "config_class",
                "app..Config",
            ),
            ("config_class = \"\"\n", "config_class", ""),
            (
                "stripped_env = \"app/shell.X\"\n",
                "stripped_env",
                "app/shell.X",
            ),
        ] {
            let message = refusal(&seedbed(body));
            assert!(message.contains(key), "{message}");
            assert!(message.contains(value), "{message}");
        }
        assert!(refusal(&seedbed("records = \"job\"\n")).contains("an array of strings"));
        assert!(refusal(&seedbed("config_class = 1\n")).contains("a string"));
    }

    #[test]
    fn reads_the_three_kinds_of_import_contract() {
        let config = Config::load(&resources().join("backend_layout")).expect("valid");
        let [layers, independence, forbidden] = config.contracts.as_slice() else {
            panic!("three contracts, found {:?}", config.contracts);
        };
        assert_eq!(layers.name, "Kernel layers");
        assert_eq!(
            layers.kind,
            ContractKind::Layers {
                layers: vec!["web".into(), "states | paths".into(), "config".into()],
                containers: vec!["backend.kernel".into()],
            }
        );
        assert_eq!(
            independence.kind,
            ContractKind::Independence {
                modules: vec!["backend.features.*".into()]
            }
        );
        assert_eq!(
            independence.ignore_imports,
            ["backend.features.jobs -> backend.features.auth"]
        );
        assert_eq!(
            forbidden.kind,
            ContractKind::Forbidden {
                source_modules: vec!["backend.api".into()],
                forbidden_modules: vec!["backend.worker".into()],
                allow_indirect_imports: true,
            }
        );
    }

    #[test]
    fn keeps_allow_entries_with_an_empty_reason_and_any_rule_name() {
        let config = Config::load(&resources().join("backend_layout")).expect("valid");
        let classes = &config.allow["classes"];
        assert_eq!(
            classes["src/backend/runtime/sandbox.py::Sandboxes"],
            "adapter over the docker daemon"
        );
        assert_eq!(classes["src/backend/runtime/paper.py::Paper"], "");
        let config = Config::parse(&seedbed("[tool.seedbed.allow.no-such-rule]\n")).expect("valid");
        assert!(config.allow["no-such-rule"].is_empty());
    }

    #[test]
    fn an_unknown_key_is_named_with_its_table_and_line() {
        assert_eq!(
            refusal(&seedbed("select = [\"E\"]\n")),
            "pyproject.toml:3: unknown key `select` in [tool.seedbed]"
        );
        assert_eq!(
            refusal(&seedbed("[tool.seedbed.owners]\nqueues = []\n")),
            "pyproject.toml:4: unknown key `queues` in [tool.seedbed.owners]"
        );
        assert_eq!(
            refusal(&seedbed("[tool.seedbed.imports]\nroots = []\n")),
            "pyproject.toml:4: unknown key `roots` in [tool.seedbed.imports]"
        );
        assert_eq!(
            refusal(&seedbed("threshold = 4\n")),
            "pyproject.toml:3: unknown key `threshold` in [tool.seedbed]"
        );
    }

    #[test]
    fn a_contract_takes_only_the_keys_of_its_type() {
        let contract = |body: &str| {
            seedbed(&format!(
                "[[tool.seedbed.imports.contracts]]\nname = \"n\"\n{body}"
            ))
        };
        assert_eq!(
            refusal(&contract(
                "type = \"independence\"\nmodules = [\"a\"]\nlayers = [\"b\"]\n"
            )),
            "pyproject.toml:7: unknown key `layers` in [tool.seedbed.imports.contracts]"
        );
        assert_eq!(
            refusal(&contract("type = \"layers\"\n")),
            "pyproject.toml:3: missing key `layers` in [tool.seedbed.imports.contracts]"
        );
        assert_eq!(
            refusal(&contract("modules = [\"a\"]\n")),
            "pyproject.toml:3: missing key `type` in [tool.seedbed.imports.contracts]"
        );
        assert_eq!(
            refusal(&contract("type = \"acyclic\"\n")),
            "pyproject.toml:5: `acyclic` for `type` in [tool.seedbed.imports.contracts] \
             is not one of layers, independence, forbidden"
        );
    }

    #[test]
    fn a_contract_whose_values_cannot_be_read_is_refused() {
        let contract = |body: &str| {
            seedbed(&format!(
                "[[tool.seedbed.imports.contracts]]\nname = \"n\"\n{body}"
            ))
        };
        let refused = |key: &str, value: &str, reason: &str| {
            format!(
                "pyproject.toml:6: `{value}` for `{key}` in [tool.seedbed.imports.contracts] {reason}"
            )
        };
        let layers = |layers: &str| contract(&format!("type = \"layers\"\nlayers = [{layers}]\n"));
        for layer in ["a | b : c", "a |", "()", "a..b", "a.*"] {
            assert_eq!(
                refusal(&layers(&format!("\"{layer}\""))),
                refused("layers", layer, "is not a layer")
            );
        }
        for listed in ["\"a\", \"a\"", "\"x | a\", \"(a)\""] {
            assert!(
                refusal(&layers(listed)).ends_with("repeats a module of the layers"),
                "{listed}"
            );
        }
        for module in ["", "a.b*", "a.**.*", "a.*.**", "a..b"] {
            assert_eq!(
                refusal(&contract(&format!(
                    "type = \"independence\"\nmodules = [\"{module}\"]\n"
                ))),
                refused("modules", module, "is not a module expression")
            );
        }
        for ignored in ["a.b", "a -> ", "a -> b -> c", "a* -> b"] {
            assert_eq!(
                refusal(&contract(&format!(
                    "type = \"independence\"\nignore_imports = [\"{ignored}\"]\nmodules = [\"a\"]\n"
                ))),
                refused("ignore_imports", ignored, "is not `importer -> imported`")
            );
        }
    }

    #[test]
    fn a_contract_may_use_wildcards_optional_layers_and_sibling_marks() {
        let text = seedbed(
            "[[tool.seedbed.imports.contracts]]\nname = \"n\"\ntype = \"layers\"\n\
             containers = [\"a.*\"]\nlayers = [\"(b)\", \"c.d | e\", \"f : g\"]\n\
             ignore_imports = [\"a.** -> b.*.c\"]\n",
        );
        assert!(Config::parse(&text).is_ok());
    }

    #[test]
    fn a_wildcard_stands_for_one_segment_and_a_double_one_for_one_or_more() {
        let matched = |expression: &str| {
            let expression = ModuleExpression::parse(expression).expect("an expression");
            ["a", "a.b", "a.b.c", "a.b.d.c"]
                .into_iter()
                .filter(|name| expression.matches(name))
                .collect::<Vec<_>>()
        };
        assert_eq!(matched("a.b"), ["a.b"]);
        assert_eq!(matched("a.*"), ["a.b"]);
        assert_eq!(matched("a.**"), ["a.b", "a.b.c", "a.b.d.c"]);
        assert_eq!(matched("a.*.c"), ["a.b.c"]);
        assert_eq!(matched("a.**.c"), ["a.b.c", "a.b.d.c"]);
    }

    #[test]
    fn a_value_of_the_wrong_type_is_refused() {
        assert_eq!(
            refusal("[tool.seedbed]\nsource = \"apps\"\n"),
            "pyproject.toml:2: `source` in [tool.seedbed] must be an array of strings, found string"
        );
        assert_eq!(
            refusal("[tool.seedbed]\nsource = [\"apps\", 1]\n"),
            "pyproject.toml:2: `source` in [tool.seedbed] must be an array of strings, found integer"
        );
        assert_eq!(
            refusal(&seedbed("[tool.seedbed.allow.classes]\n\"a.py::A\" = 1\n")),
            "pyproject.toml:4: `a.py::A` in [tool.seedbed.allow.classes] must be a string, found integer"
        );
        assert_eq!(
            refusal(&seedbed("allow = [\"classes\"]\n")),
            "pyproject.toml:3: `allow` in [tool.seedbed] must be a table, found array"
        );
    }

    #[test]
    fn a_config_that_names_nothing_to_check_is_refused() {
        assert_eq!(
            refusal("[project]\nname = \"x\"\n"),
            "pyproject.toml: no [tool.seedbed] table"
        );
        assert_eq!(
            Config::parse("[tool.seedbed]\nsource = []\n"),
            Err(ProjectError::NoRoots)
        );
        let missing = resources().join("pyproject.toml");
        assert_eq!(
            Config::load(resources()),
            Err(ProjectError::MissingPyproject { path: missing })
        );
    }

    #[test]
    fn invalid_toml_is_refused_with_its_line() {
        assert!(
            refusal("[tool.seedbed]\nsource = [\n\nx").starts_with("pyproject.toml:4: "),
            "{}",
            refusal("[tool.seedbed]\nsource = [\n\nx")
        );
    }

    #[test]
    fn roots_are_normalised_and_stay_inside_the_project() {
        let config = Config::parse("[tool.seedbed]\nsource = [\"./apps/\"]\ntests = [\"./\"]\n")
            .expect("valid");
        assert_eq!(config.source, ["apps"]);
        assert_eq!(config.tests, ["."]);
        for root in ["/apps", "../apps", "apps/../hub", ""] {
            assert_eq!(
                refusal(&format!("[tool.seedbed]\nsource = [\"{root}\"]\n")),
                format!(
                    "pyproject.toml:2: `{root}` for `source` in [tool.seedbed] \
                     is not a path inside the project"
                )
            );
        }
        assert_eq!(
            Config::parse("[tool.seedbed]\nsource = [\"apps\"]\ntests = [\"apps/\"]\n"),
            Err(ProjectError::RepeatedRoot {
                root: "apps".into()
            })
        );
    }

    #[test]
    fn an_exclude_pattern_that_excludes_nothing_is_refused() {
        for pattern in ["", "#vendor", "!vendor"] {
            assert_eq!(
                refusal(&seedbed(&format!("exclude = [\"{pattern}\"]\n"))),
                format!(
                    "pyproject.toml:3: `{pattern}` for `exclude` in [tool.seedbed] \
                     is not a pattern that excludes files"
                )
            );
        }
    }

    #[test]
    fn an_exclude_pattern_with_a_dot_segment_or_a_backslash_is_refused() {
        for pattern in [
            ".",
            "..",
            "./",
            "./.",
            "../vendor",
            "a/./gen",
            "a/../gen",
            "vendor/.",
            "**/..",
            "a\\gen",
        ] {
            assert_eq!(
                refusal(&seedbed(&format!("exclude = ['{pattern}']\n"))),
                format!(
                    "pyproject.toml:3: `{pattern}` for `exclude` in [tool.seedbed] \
                     is not a pattern that excludes files"
                )
            );
        }
    }

    #[test]
    fn the_target_is_the_oldest_version_the_project_supports() {
        let version = |major, minor| Some(PythonVersion { major, minor });
        assert_eq!(target(">=3.14,<3.15"), version(3, 14));
        assert_eq!(target("<4, >= 3.11.2"), version(3, 11));
        assert_eq!(target("~=3.12"), version(3, 12));
        assert_eq!(target("==3.13.*"), version(3, 13));
        assert_eq!(target(">=3.10,>3.11,!=3.12.1"), version(3, 11));
        assert_eq!(target(">=3.15.0rc1"), version(3, 15));
        assert_eq!(target(">=3"), version(3, 0));
        assert_eq!(target("<3.15"), None);
        assert_eq!(target(""), None);
        assert_eq!(Config::parse(&seedbed("")).expect("valid").target, None);
    }

    #[test]
    fn a_malformed_requires_python_is_refused() {
        for requires in ["3.14", ">=three", "^3.12", ">=3.x"] {
            assert_eq!(
                refusal(&format!(
                    "[project]\nrequires-python = \"{requires}\"\n{}",
                    seedbed("")
                )),
                format!(
                    "pyproject.toml:2: `{requires}` for `requires-python` in [project] \
                     is not a version specifier"
                )
            );
        }
    }
    #[test]
    fn text_after_a_version_is_refused() {
        for requires in [
            ">=3.12 <4",
            ">=3.12;<4",
            ">=3.12 || <4",
            ">=3.12foo",
            ">=3.1_2",
            ">=3.12.",
            ">=3.12rc.",
            ">=3.12.*",
            ">=3.12+local",
            "==3.12.* <4",
        ] {
            assert_eq!(
                refusal(&format!(
                    "[project]\nrequires-python = \"{requires}\"\n{}",
                    seedbed("")
                )),
                format!(
                    "pyproject.toml:2: `{requires}` for `requires-python` in [project] \
                     is not a version specifier"
                )
            );
        }
    }

    #[test]
    fn every_version_spelling_of_pep_440_is_read() {
        for (requires, minor) in [
            (">=3.12", 12),
            (">=3.12.1", 12),
            ("==3.14.*", 14),
            ("~=3.12", 12),
            ("~=3.12.0", 12),
            (">=3.12,<4", 12),
            (">=3.12, <4", 12),
            (">= 3.12", 12),
            (">=3.12,!=3.12.1", 12),
            ("===3.12", 12),
            (">=3.14rc1", 14),
            (">=3.14.0b2", 14),
            (">=3.14.0a1.post2.dev3", 14),
            (">=3.14.0-1", 14),
            (">=v3.14.0RC1", 14),
            ("==3.14.0+local.1", 14),
        ] {
            assert_eq!(
                target(requires),
                Some(PythonVersion { major: 3, minor }),
                "{requires}"
            );
        }
    }

    #[test]
    fn many_allow_entries_are_read_in_linear_time() {
        let mut text =
            "[tool.seedbed]\nsource = [\"apps\"]\n[tool.seedbed.allow.classes]\n".to_owned();
        for number in 0..40_000 {
            writeln!(text, "\"apps/a.py::name{number}\" = \"needed\"").expect("writable");
        }
        let (sent, received) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            sent.send(Config::parse(&text).map(|c| c.allow["classes"].len()))
        });
        let read = received
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("parsing ends in time");
        assert_eq!(read, Ok(40_000));
    }

    #[cfg(unix)]
    #[test]
    fn a_pyproject_that_is_a_link_or_not_a_regular_file_is_not_read() {
        let folder = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("linked_pyproject");
        if folder.exists() {
            std::fs::remove_dir_all(&folder).expect("removed");
        }
        std::fs::create_dir_all(&folder).expect("made");
        std::fs::write(
            folder.join("real.toml"),
            "[tool.seedbed]\nsource = [\"a\"]\n",
        )
        .expect("written");
        let path = folder.join("pyproject.toml");
        std::os::unix::fs::symlink("real.toml", &path).expect("linked");
        let linked = loaded(&folder);
        std::fs::remove_file(&path).expect("removed");
        let made = std::process::Command::new("mkfifo")
            .arg(&path)
            .status()
            .expect("mkfifo runs");
        assert!(made.success());
        let piped = loaded(&folder);
        for (result, why) in [(linked, "symbolic link"), (piped, "not a regular file")] {
            let Err(ProjectError::Unreadable { reason, .. }) = result else {
                panic!("it is read: {result:?}");
            };
            assert!(reason.contains(why), "{reason}");
        }
    }

    #[test]
    fn reads_owned_literals_and_guarded_awaits() {
        let config = Config::parse(&seedbed(
            "[[tool.seedbed.owned]]\nkind = \"dict-key\"\nvalue = \"status\"\nowners = [\"apps/a.py\"]\nwithin = [\"apps\"]\n\
             [[tool.seedbed.owned]]\nkind = \"string-prefix\"\nvalue = \"/tmp/\"\nowners = [\"**/b.py\"]\n\
             [[tool.seedbed.owned]]\nkind = \"identifier\"\nvalue = \"Telemetry\"\nowners = [\"apps\"]\n\
             [[tool.seedbed.guarded]]\nfirst = [\"a.save\"]\nsecond = [\"a.publish\", \"b.publish\"]\ndecorator = \"a.whole\"\n",
        ))
        .expect("the config is valid");
        let [key, prefix, identifier] = config.owned.as_slice() else {
            panic!("three rows, found {:?}", config.owned);
        };
        assert_eq!(key.kind, OwnedKind::DictKey);
        assert_eq!(key.value, "status");
        assert_eq!(key.owners, ["apps/a.py"]);
        assert_eq!(key.within, ["apps"]);
        assert_eq!(prefix.kind, OwnedKind::StringPrefix);
        assert_eq!(prefix.owners, ["**/b.py"]);
        assert!(prefix.within.is_empty());
        assert_eq!(identifier.kind, OwnedKind::Identifier);
        let [guarded] = config.guarded.as_slice() else {
            panic!("one row, found {:?}", config.guarded);
        };
        assert_eq!(guarded.first, ["a.save"]);
        assert_eq!(guarded.second, ["a.publish", "b.publish"]);
        assert_eq!(guarded.decorator, "a.whole");
    }

    #[test]
    fn an_owned_row_needs_a_known_kind_a_value_and_owners() {
        let row = |body: &str| refusal(&seedbed(&format!("[[tool.seedbed.owned]]\n{body}")));
        let full = "value = \"v\"\nowners = [\"apps\"]\n";
        assert_eq!(
            row(&format!("kind = \"key\"\n{full}")),
            "pyproject.toml:4: `key` for `kind` in [tool.seedbed.owned] is not one of dict-key, string-prefix, identifier"
        );
        assert_eq!(
            row(full),
            "pyproject.toml:3: missing key `kind` in [tool.seedbed.owned]"
        );
        assert_eq!(
            row("kind = \"dict-key\"\nvalue = \"\"\nowners = [\"apps\"]\n"),
            "pyproject.toml:5: `` for `value` in [tool.seedbed.owned] is empty"
        );
        assert_eq!(
            row("kind = \"dict-key\"\nvalue = \"v\"\nowners = []\n"),
            "pyproject.toml:6: `[]` for `owners` in [tool.seedbed.owned] is empty"
        );
        assert_eq!(
            row(&format!("kind = \"dict-key\"\n{full}within = []\n")),
            "pyproject.toml:7: `[]` for `within` in [tool.seedbed.owned] is empty"
        );
        assert_eq!(
            row("kind = \"dict-key\"\nvalue = \"v\"\nowners = [\"/apps\"]\n"),
            "pyproject.toml:6: `/apps` for `owners` in [tool.seedbed.owned] is not a path inside the project"
        );
        assert_eq!(
            row(&format!("kind = \"dict-key\"\n{full}owner = []\n")),
            "pyproject.toml:7: unknown key `owner` in [tool.seedbed.owned]"
        );
    }

    #[test]
    fn a_guarded_row_needs_two_groups_and_a_decorator() {
        let row = |body: &str| refusal(&seedbed(&format!("[[tool.seedbed.guarded]]\n{body}")));
        assert_eq!(
            row("first = []\nsecond = [\"a.b\"]\ndecorator = \"a.c\"\n"),
            "pyproject.toml:4: `[]` for `first` in [tool.seedbed.guarded] is empty"
        );
        assert_eq!(
            row("first = [\"a.b\"]\nsecond = [\"\"]\ndecorator = \"a.c\"\n"),
            "pyproject.toml:5: `` for `second` in [tool.seedbed.guarded] is empty"
        );
        assert_eq!(
            row("first = [\"a.b\"]\nsecond = [\"a.c\"]\n"),
            "pyproject.toml:3: missing key `decorator` in [tool.seedbed.guarded]"
        );
        assert_eq!(
            row("first = [\"a.b\"]\nsecond = [\"a.c\"]\ndecorator = \"a.d\"\nthird = []\n"),
            "pyproject.toml:7: unknown key `third` in [tool.seedbed.guarded]"
        );
    }

    fn loaded(folder: &std::path::Path) -> Result<Config, ProjectError> {
        let folder = folder.to_path_buf();
        let (sent, received) = std::sync::mpsc::channel();
        std::thread::spawn(move || drop(sent.send(Config::load(&folder))));
        received
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("nothing blocks")
    }

    #[test]
    fn reads_the_guides_as_paths() {
        let config = Config::parse(&seedbed("guides = [\"docs/guide.md\", \"./README.md\"]\n"))
            .expect("valid");
        assert_eq!(config.guides, ["docs/guide.md", "README.md"]);
        let config = Config::parse(&seedbed("")).expect("valid");
        assert!(config.guides.is_empty());
    }

    #[test]
    fn refuses_a_guide_that_is_not_a_path() {
        for guide in ["docs/*.md", "../out.md", "/root.md"] {
            let refused = refusal(&seedbed(&format!("guides = [\"{guide}\"]\n")));
            assert!(refused.contains("guides"), "{refused}");
        }
    }
}
