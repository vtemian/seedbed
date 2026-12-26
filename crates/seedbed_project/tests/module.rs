#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use seedbed_project::{Config, Module, ModuleRoots};

    fn roots(layout: &str) -> ModuleRoots {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("resources")
            .join(layout);
        let config = Config::load(&folder).expect("the config is valid");
        ModuleRoots::new(&folder, &config)
    }

    fn roots_of(layout: &str, body: &str) -> ModuleRoots {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("resources")
            .join(layout);
        let config = Config::parse(&format!("[tool.seedbed]\n{body}")).expect("valid");
        ModuleRoots::new(&folder, &config)
    }

    fn name(roots: &ModuleRoots, path: &str) -> Option<String> {
        roots.module_of(path).map(|module| module.name)
    }

    fn module(name: &str, is_package: bool) -> Module {
        Module {
            name: name.to_owned(),
            is_package,
            is_private: false,
            is_in_package: true,
        }
    }

    #[test]
    fn private_names_and_packages_are_read_from_the_folders() {
        let roots = roots("backend_layout");
        let read = |path: &str| {
            let module = roots.module_of(path).expect("a module");
            (module.is_private, module.is_in_package)
        };
        assert_eq!(read("src/backend/_hidden.py"), (true, true));
        assert_eq!(read("src/backend/__main__.py"), (false, true));
        assert_eq!(read("src/backend/_vendor/features/jobs.py"), (false, false));
        assert_eq!(read("scripts/_release.py"), (true, false));
        assert_eq!(read("scripts/_tools/release.py"), (false, false));
    }

    #[test]
    fn a_root_with_an_init_file_is_itself_a_package() {
        let roots = roots("backend_layout");
        assert_eq!(
            roots.module_of("src/backend/features/jobs/routes.py"),
            Some(module("backend.features.jobs.routes", false))
        );
        assert_eq!(
            roots.module_of("src/backend/features/jobs/__init__.py"),
            Some(module("backend.features.jobs", true))
        );
        assert_eq!(
            roots.module_of("src/backend/__init__.py"),
            Some(module("backend", true))
        );
        assert_eq!(
            name(&roots, "tests/conftest.py").as_deref(),
            Some("tests.conftest")
        );
        assert_eq!(name(&roots, "tools/scan.py").as_deref(), Some("tools.scan"));
    }

    #[test]
    fn a_root_without_an_init_file_is_where_names_start() {
        let backend = roots("backend_layout");
        assert_eq!(
            name(&backend, "scripts/release.py").as_deref(),
            Some("release")
        );
        let apps = roots("apps_layout");
        assert_eq!(
            name(&apps, "assets/studio/tools/generators/mesh.py").as_deref(),
            Some("generators.mesh")
        );
        assert_eq!(
            name(&apps, "typings/environ.pyi").as_deref(),
            Some("environ")
        );
        assert_eq!(
            name(&apps, "typings/allauth/views.pyi").as_deref(),
            Some("allauth.views")
        );
    }

    #[test]
    fn the_src_folder_and_the_project_folder_work_as_roots() {
        let src = roots_of("backend_layout", "source = [\"src\"]\n");
        assert_eq!(
            name(&src, "src/backend/main.py").as_deref(),
            Some("backend.main")
        );
        let flat = roots_of("apps_layout", "source = [\".\"]\n");
        assert_eq!(
            name(&flat, "apps/stories/models.py").as_deref(),
            Some("apps.stories.models")
        );
        assert_eq!(name(&flat, "manage.py").as_deref(), Some("manage"));
    }

    #[test]
    fn a_root_inside_a_package_keeps_the_full_name() {
        let roots = roots_of(
            "backend_layout",
            "source = [\"src/backend/features/jobs\"]\n",
        );
        assert_eq!(
            name(&roots, "src/backend/features/jobs/views.py").as_deref(),
            Some("backend.features.jobs.views")
        );
    }

    #[test]
    fn a_folder_without_an_init_file_inside_a_root_is_a_package() {
        let roots = roots("backend_layout");
        assert_eq!(
            name(&roots, "src/backend/kernel/data/db.py").as_deref(),
            Some("backend.kernel.data.db")
        );
        assert_eq!(
            name(&roots, "src/backend/kernel/data/db.pyi").as_deref(),
            Some("backend.kernel.data.db")
        );
    }

    #[test]
    fn a_nested_root_does_not_change_a_name() {
        let roots = roots("apps_layout");
        assert_eq!(
            name(&roots, "apps/stories/tests/test_models.py").as_deref(),
            Some("apps.stories.tests.test_models")
        );
    }

    #[test]
    fn a_nested_source_root_is_an_import_root_of_its_own() {
        let apps = roots_of(
            "apps_layout",
            "source = [\".\", \"assets/studio/tools\", \"typings\"]\n",
        );
        assert_eq!(
            name(&apps, "assets/studio/tools/generators/sewing.py").as_deref(),
            Some("generators.sewing")
        );
        assert_eq!(
            name(&apps, "typings/allauth/x.pyi").as_deref(),
            Some("allauth.x")
        );
        assert_eq!(
            name(&apps, "apps/stories/models.py").as_deref(),
            Some("apps.stories.models")
        );
        let backend = roots_of("backend_layout", "source = [\".\", \"src/backend\"]\n");
        assert_eq!(
            name(&backend, "src/backend/x.py").as_deref(),
            Some("backend.x")
        );
    }

    #[test]
    fn a_source_root_names_the_files_of_a_root_around_it() {
        let apps = roots_of("apps_layout", "source = [\"typings\"]\ntests = [\".\"]\n");
        assert_eq!(
            name(&apps, "typings/environ.pyi").as_deref(),
            Some("environ")
        );
    }

    #[test]
    fn a_file_root_is_a_module() {
        let roots = roots("apps_layout");
        assert_eq!(name(&roots, "manage.py").as_deref(), Some("manage"));
    }

    #[test]
    fn a_path_no_import_can_name_has_no_module() {
        let roots = roots("apps_layout");
        assert_eq!(roots.module_of("hub/unlisted.py"), None);
        assert_eq!(roots.module_of("apps/stories/v1.2/models.py"), None);
        assert_eq!(roots.module_of("apps/stories/models.old.py"), None);
        assert_eq!(roots.module_of("typings/__init__.py"), None);
        assert_eq!(roots.module_of("apps/README.md"), None);
        assert_eq!(
            name(&roots, "apps/stories/migrations/0001_initial.py").as_deref(),
            Some("apps.stories.migrations.0001_initial")
        );
    }

    #[test]
    fn a_relative_import_resolves_from_the_package_of_the_file() {
        let file = module("backend.features.jobs", false);
        assert_eq!(
            file.resolve(1, Some("auth")).as_deref(),
            Some("backend.features.auth")
        );
        assert_eq!(file.resolve(1, None).as_deref(), Some("backend.features"));
        assert_eq!(
            file.resolve(2, Some("kernel.data")).as_deref(),
            Some("backend.kernel.data")
        );
        let package = module("backend.features.jobs", true);
        assert_eq!(
            package.resolve(1, Some("views")).as_deref(),
            Some("backend.features.jobs.views")
        );
        assert_eq!(
            package.resolve(1, None).as_deref(),
            Some("backend.features.jobs")
        );
        assert_eq!(package.resolve(3, None).as_deref(), Some("backend"));
    }

    #[test]
    fn an_absolute_import_keeps_its_name() {
        let file = module("backend.main", false);
        assert_eq!(file.resolve(0, Some("os.path")).as_deref(), Some("os.path"));
        assert_eq!(file.resolve(0, None), None);
    }

    #[test]
    fn a_relative_import_past_the_top_package_resolves_to_nothing() {
        assert_eq!(module("manage", false).resolve(1, Some("x")), None);
        assert_eq!(module("backend.main", false).resolve(2, None), None);
        assert_eq!(module("backend", true).resolve(2, Some("x")), None);
        assert_eq!(module("backend", true).resolve(u32::MAX, None), None);
    }

    fn made(name: &str, files: &[&str]) -> PathBuf {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        for path in files {
            let path = folder.join(path);
            std::fs::create_dir_all(path.parent().expect("a parent")).expect("made");
            std::fs::write(path, "").expect("written");
        }
        folder
    }

    fn made_roots(folder: &Path, body: &str) -> ModuleRoots {
        let config = Config::parse(&format!("[tool.seedbed]\n{body}")).expect("valid");
        ModuleRoots::new(folder, &config)
    }

    #[test]
    fn each_folder_a_source_pattern_matches_is_a_root() {
        let folder = made(
            "module_pattern",
            &["packages/a/src/one/m.py", "packages/b/src/two/__init__.py"],
        );
        let roots = made_roots(&folder, "source = [\"packages/*/src\"]\n");
        assert_eq!(
            name(&roots, "packages/a/src/one/m.py").as_deref(),
            Some("one.m")
        );
        assert_eq!(
            name(&roots, "packages/b/src/two/__init__.py").as_deref(),
            Some("two")
        );
        assert_eq!(name(&roots, "packages/a/other.py"), None);
    }

    #[test]
    fn a_test_pattern_inside_a_source_root_keeps_the_source_name() {
        let folder = made(
            "module_test_pattern",
            &["src/pkg/tests/test_a.py", "src/pkg/m.py", "extra/test_b.py"],
        );
        let roots = made_roots(
            &folder,
            "source = [\"src\"]\ntests = [\"src/*/tests\", \"**/test_*.py\"]\n",
        );
        assert_eq!(
            name(&roots, "src/pkg/tests/test_a.py").as_deref(),
            Some("pkg.tests.test_a")
        );
        assert_eq!(name(&roots, "extra/test_b.py").as_deref(), Some("test_b"));
    }
}
