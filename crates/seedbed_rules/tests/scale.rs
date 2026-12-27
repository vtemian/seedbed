#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::fs;
    use std::time::{Duration, Instant};

    use seedbed_project::{Config, Role, SourceFile, Tree};
    use seedbed_rules::{Rule, Runner, all};

    fn findings(rule: &str, source: &str) -> usize {
        let folder = format!(
            "seedbed_scale_{rule}_{}_{}",
            source.len(),
            std::process::id()
        );
        let folder = std::env::temp_dir().join(folder);
        fs::create_dir_all(&folder).expect("writable");
        fs::write(folder.join("a.py"), source).expect("writable");
        let rules: Vec<&Rule> = all()
            .iter()
            .copied()
            .filter(|one| one.name == rule)
            .collect();
        let config = "[tool.seedbed]\nsource = [\".\"]\nrecords = [\"job\"]\n";
        let config = Config::parse(config).expect("valid");
        let tree = Tree::new(&folder, &config).expect("readable");
        let runner = Runner {
            root: &folder,
            config: &config,
            rules: &rules,
        };
        let files = vec![SourceFile {
            path: "a.py".to_owned(),
            role: Role::Production,
        }];
        let started = Instant::now();
        let report = runner.run(files, &tree).expect("readable");
        assert!(started.elapsed() < Duration::from_secs(30));
        fs::remove_dir_all(&folder).expect("removable");
        report.diagnostics.len()
    }

    #[test]
    fn vocabulary_reads_a_long_chain_of_classes_in_linear_time() {
        let mut source =
            "from enum import StrEnum\nclass C0(StrEnum):\n    WORD = \"word\"\n".to_owned();
        for at in 1..12_000 {
            writeln!(source, "class C{at}(C{}): pass", at - 1).expect("a string is writable");
        }
        assert_eq!(findings("vocabulary", &source), 0);
    }

    fn chain(before: &str, root: &str, class: &str) -> String {
        let mut source = format!("{before}\nclass C0({root}): pass\n");
        for at in 1..12_000 {
            let class = class.replace("NAME", &format!("C{at}(C{})", at - 1));
            source.push_str(&class);
        }
        source
    }

    #[test]
    fn a_long_chain_of_classes_is_searched_for_a_metaclass_once() {
        let class = "class NAME:\n    def m(self): pass\n";
        let rule = "invalid-first-argument-name-for-class-method";
        assert_eq!(findings(rule, &chain("", "object", class)), 0);
        assert_eq!(findings(rule, &chain("", "type", class)), 11_999);
    }

    #[test]
    fn a_long_chain_of_classes_is_searched_for_an_enumeration_once() {
        let class = "class NAME:\n    @cache\n    def m(self): pass\n";
        let rule = "cached-instance-method";
        let before = "from enum import Enum\nfrom functools import cache";
        assert_eq!(findings(rule, &chain(before, "object", class)), 11_999);
        assert_eq!(findings(rule, &chain(before, "Enum", class)), 0);
        let class = "@dataclass\nclass NAME: pass\n";
        let rule = "dataclass-enum";
        let before = "from enum import Enum\nfrom dataclasses import dataclass";
        assert_eq!(findings(rule, &chain(before, "object", class)), 0);
        assert_eq!(findings(rule, &chain(before, "Enum", class)), 11_999);
    }

    #[test]
    fn a_long_chain_of_classes_is_searched_for_a_named_base_once() {
        let class = "class NAME:\n    myVar = []\n";
        let before = "from pydantic import BaseModel\nfrom typing import TypedDict";
        let rule = "mutable-class-default";
        assert_eq!(findings(rule, &chain(before, "object", class)), 11_999);
        assert_eq!(findings(rule, &chain(before, "BaseModel", class)), 0);
        let rule = "mixed-case-variable-in-class-scope";
        assert_eq!(findings(rule, &chain(before, "object", class)), 11_999);
        assert_eq!(findings(rule, &chain(before, "TypedDict", class)), 0);
        let class = "class NAME:\n    def visit_Name(self): pass\n";
        let before = "from ast import NodeVisitor";
        let rule = "invalid-function-name";
        assert_eq!(findings(rule, &chain(before, "object", class)), 11_999);
        assert_eq!(findings(rule, &chain(before, "NodeVisitor", class)), 0);
    }

    #[test]
    fn record_shapes_settles_a_key_bound_many_times_once() {
        let mut source = "def f(job):\n".to_owned();
        for _ in 0..12_000 {
            source.push_str("    KEY = \"a\"\n    job[KEY]\n");
        }
        assert_eq!(findings("record-shapes", &source), 12_000);
    }

    #[test]
    fn a_method_receiver_reads_the_class_of_many_methods_once() {
        let source = format!("class C(B):\n{}", "    def m(x): pass\n".repeat(30_000));
        let rule = "invalid-first-argument-name-for-method";
        assert_eq!(findings(rule, &source), 30_000);
    }

    #[test]
    fn a_load_before_global_is_found_among_many_scopes_in_linear_time() {
        let source = "def f():\n    a\n    global a\n".repeat(30_000);
        let rule = "load-before-global-declaration";
        assert_eq!(findings(rule, &source), 30_000);
    }

    #[test]
    fn a_class_attribute_bound_many_times_is_looked_up_once() {
        let source = format!("class C:\n{}", "    id = 1\n".repeat(60_000));
        assert_eq!(findings("builtin-variable-shadowing", &source), 0);
    }

    #[test]
    fn one_liners_compares_a_function_defined_many_times_once() {
        let source = "def f(a):\n    return str(a)\n".repeat(20_000);
        assert_eq!(findings("one-liners", &source), 20_000);
    }

    #[test]
    fn one_liners_reads_a_function_that_calls_itself_in_linear_time() {
        let source = "def f():\n    return f()\n".repeat(20_000);
        assert_eq!(findings("one-liners", &source), 20_000);
    }

    #[test]
    fn unused_variables_reads_past_many_handlers_of_one_name_in_linear_time() {
        let handled = "    try:\n        pass\n    except E as e:\n        pass\n    e\n";
        let source = format!("def f():\n{}", handled.repeat(16_000));
        assert_eq!(findings("unused-variable", &source), 16_000);
    }

    #[test]
    fn a_name_imported_and_read_many_times_is_indexed_in_linear_time() {
        let mut source = String::new();
        for at in 0..4_000 {
            let import = format!("try:\n    from m{at} import a\nexcept E:\n    pass\na()\n");
            source.push_str(&import);
        }
        assert_eq!(findings("unused", &source), 0);
    }

    fn classes_after(imports: usize, classes: usize) -> String {
        let mut source = "if a:\n    from pydantic import BaseModel as Base\n".to_owned();
        for at in 0..imports {
            let import = format!("if a > {at}:\n    from outside{at} import Other as Base\n");
            source.push_str(&import);
        }
        for at in 0..classes {
            let class = format!("class C{at}(Base):\n    field_{at}: int = 0\n");
            source.push_str(&class);
        }
        for at in 0..classes {
            writeln!(source, "print(C{at})").expect("a string is writable");
        }
        source
    }

    #[test]
    fn a_class_knows_a_base_bound_seventy_times() {
        let source = classes_after(70, 9);
        assert_eq!(findings("classes", &source), 0);
        assert_eq!(findings("unused", &source), 0);
    }

    #[test]
    fn a_class_whose_base_is_bound_too_often_to_read_is_left_alone() {
        let mut source = classes_after(6_000, 2_000);
        source.push_str("class Heir(C1999):\n    field_of_heir: int = 0\nprint(Heir)\n");
        assert_eq!(findings("classes", &source), 0);
        assert_eq!(findings("unused", &source), 0);
    }

    #[test]
    fn a_function_named_by_a_name_bound_too_often_to_read_is_left_alone() {
        let mut source = "def read(a):\n    return str(a)\n".to_owned();
        for at in 0..3_000 {
            let bound = format!(
                "if a > {at}:\n    from a import read as run\nelse:\n    from m{at} import run\n"
            );
            source.push_str(&bound);
            source.push_str("take(run)\nif b:\n    from other import run\n");
        }
        assert_eq!(findings("one-liners", &source), 0);
    }

    #[test]
    fn a_builtin_is_looked_up_without_reading_every_import() {
        let mut source = String::new();
        for at in 0..10_000 {
            writeln!(source, "import m{at}").expect("a string is writable");
        }
        for _ in 0..20_000 {
            source.push_str("for x in list((1, 2)): pass\n");
        }
        assert_eq!(findings("unnecessary-list-cast", &source), 20_000);
    }

    #[test]
    fn a_builtin_is_looked_up_in_many_functions_that_import() {
        let mut source = String::new();
        for at in 0..20_000 {
            let function =
                format!("def f{at}():\n    import m{at}\n    for x in list((1, 2)): pass\n");
            source.push_str(&function);
        }
        assert_eq!(findings("unnecessary-list-cast", &source), 20_000);
    }
}
