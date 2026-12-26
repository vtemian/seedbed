#[cfg(test)]
mod tests {
    use seedbed_python_ast::{Ast, NodeType};
    use seedbed_python_semantic::{BindingKind, Place};
    use seedbed_python_semantic::{Dialect, Semantic, Target};

    fn targets(source: &str, name: &str) -> Vec<Target> {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        semantic
            .references()
            .zip(linear.targets())
            .filter(|((_, reference), _)| semantic.name(reference.name) == name)
            .map(|(_, target)| *target)
            .collect()
    }

    fn unused(source: &str) -> Vec<String> {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        linear
            .finals()
            .iter()
            .filter(|binding| !linear.is_used(**binding))
            .map(|binding| semantic.name(semantic.binding(*binding).name).to_owned())
            .collect()
    }

    #[test]
    fn a_read_of_a_name_only_annotated_is_kept_with_the_annotation() {
        let Ok(ast) = Ast::read("a: int\na\na = 1\na\n".into()) else {
            panic!("refused");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        let lines: Vec<usize> = linear
            .annotation_reads()
            .iter()
            .map(|(_, reference)| semantic.reference(*reference).range.start)
            .collect();
        assert_eq!(lines, [7]);
    }

    #[test]
    fn a_module_read_sees_only_what_is_bound_above_it() {
        assert_eq!(targets("print(a)\na = 1\n", "a"), [Target::Undefined]);
        assert!(matches!(
            targets("def f():\n    a\na = 1\n", "a")[..],
            [Target::Binding(_)]
        ));
    }

    #[test]
    fn a_global_declaration_defines_the_name_from_the_function_on() {
        let source = "print(a)\ndef f():\n    global a\nprint(a)\n";
        assert_eq!(targets(source, "a"), [Target::Undefined, Target::Implicit]);
    }

    #[test]
    fn a_global_declaration_leaves_an_existing_binding_in_place() {
        let source =
            "a = 0\ndef f():\n    global a\nclass C:\n    def g(self):\n        a\n        a = 1\n";
        assert!(matches!(targets(source, "a")[..], [Target::Binding(_)]));
    }

    #[test]
    fn redefinitions_share_their_use_with_later_bindings() {
        assert_eq!(unused("a = 1\nprint(a)\na = 2\n"), Vec::<String>::new());
        assert_eq!(unused("a = 1\ndel a\na = 2\n"), ["a"]);
    }

    #[test]
    fn only_a_stub_reads_a_name_that_is_declared_and_not_bound() {
        let Ok(ast) = Ast::read("x: int\nx\n".into()) else {
            panic!("refused");
        };
        let read = |dialect: Dialect| {
            let semantic = Semantic::new(&ast, dialect);
            let mut references = semantic.references();
            let (id, _) = references
                .find(|(_, reference)| semantic.name(reference.name) == "x")
                .expect("a read of x");
            semantic.linear(&ast).target(id)
        };
        assert!(matches!(read(Dialect::stub(14)), Target::Binding(_)));
        assert_eq!(read(Dialect::module(14)), Target::Undefined);
    }

    #[test]
    fn a_lookup_by_name_skips_a_bare_declaration_that_a_read_in_a_stub_reaches() {
        let source = "def f(a):\n    dict: int\n    dict.fromkeys(a, [])\n";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused");
        };
        let semantic = Semantic::new(&ast, Dialect::stub(14));
        let linear = semantic.linear(&ast);
        let mut references = semantic.references();
        let (id, reference) = references
            .find(|(_, reference)| semantic.name(reference.name) == "dict")
            .expect("a read of dict");
        assert!(matches!(linear.target(id), Target::Binding(_)));
        let looked_up = linear.named((&semantic, &ast), reference.place, "dict");
        assert_eq!(looked_up, Target::Builtin);
    }

    #[test]
    fn a_stub_reads_bases_and_types_at_the_end_of_the_file() {
        let Ok(ast) = Ast::read("class A(B): ...\nx: int = y\nclass B: ...\ny = 1\n".into()) else {
            panic!("refused");
        };
        let semantic = Semantic::new(&ast, Dialect::stub(14));
        let linear = semantic.linear(&ast);
        let undefined: Vec<&str> = semantic
            .references()
            .zip(linear.targets())
            .filter(|(_, target)| **target == Target::Undefined)
            .map(|((_, reference), _)| semantic.name(reference.name))
            .collect();
        assert_eq!(undefined, ["y"]);
    }

    #[test]
    fn deleting_a_declared_name_is_defined_and_an_annotation_counts_as_used() {
        let source = "def f():\n    x = 1\n    def g():\n        nonlocal x\n        del x\n";
        assert_eq!(targets(source, "x"), [Target::Implicit]);
        assert_eq!(
            unused("def f():\n    y: int\n    y\nf\n"),
            Vec::<String>::new()
        );
    }

    #[test]
    fn only_types_that_ruff_reads_count_as_uses() {
        let alias = "import n\nfrom typing import TypeAlias\nx: TypeAlias = 'n.int8'\nx\n";
        assert_eq!(unused(alias), Vec::<String>::new());
        let tuple =
            "import n\nfrom typing import NamedTuple\nT = NamedTuple('n', [('a', 'n.i')])\nT\n";
        assert_eq!(unused(tuple), Vec::<String>::new());
        let forward = "import n\nfrom typing import ForwardRef\nForwardRef('n.List')\n";
        assert_eq!(unused(forward), ["n"]);
    }

    #[test]
    fn a_global_declaration_does_not_define_a_name_deleted_above_it() {
        let source = "def f():\n    del x\n    global x\n    del x\n";
        assert_eq!(targets(source, "x"), [Target::Undefined, Target::Implicit]);
    }

    #[test]
    fn an_indented_quoted_type_reads_no_name() {
        assert_eq!(unused("import a\nx: ' a'\nx\n"), ["a"]);
        assert_eq!(unused("import a\nx: 'a'\nx\n"), Vec::<String>::new());
    }

    #[test]
    fn a_literal_inside_a_quoted_type_is_read_by_what_it_resolves_to() {
        let guessed = "x: \"Literal['y']\"\n";
        assert_eq!(targets(guessed, "y"), [Target::Undefined]);
        let known = "from typing import Literal\nx: \"Literal['y']\"\n";
        assert_eq!(targets(known, "y"), []);
        let foreign = "from other import Literal\nx: \"list[Literal['y']]\"\n";
        assert_eq!(targets(foreign, "y"), [Target::Undefined]);
    }

    fn shadowed(source: &str) -> Vec<(String, bool)> {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        linear
            .shadowings()
            .iter()
            .map(|found| {
                let name = semantic.name(semantic.binding(found.later).name);
                (name.to_owned(), found.same_scope)
            })
            .collect()
    }

    fn early(source: &str) -> usize {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        semantic.linear(&ast).early_reads().len()
    }

    #[test]
    fn a_declared_name_and_a_type_parameter_shadow_nothing() {
        assert_eq!(
            shadowed("import os\ndef f():\n    global os\n    os = 1\n"),
            []
        );
        assert_eq!(shadowed("import U\nclass C[U]: pass\n"), []);
        assert_eq!(
            shadowed("import os\ndef f():\n    os = 1\n"),
            [("os".to_owned(), false)]
        );
    }

    #[test]
    fn only_a_read_in_the_body_of_the_function_is_early() {
        assert_eq!(early("x = 1\ndef f():\n    print(x)\n    x = 2\n"), 1);
        assert_eq!(early("x = 1\ndef f():\n    class x(x): pass\n"), 0);
        assert_eq!(early("def f():\n    x\n    del x\n"), 0);
        assert_eq!(early("a: 'c'\ndef c():\n    a += 'a'\n"), 1);
    }

    #[test]
    fn a_nonlocal_declaration_uses_the_outer_name() {
        let source = "def f():\n    x = 1\n    def g():\n        nonlocal x\n    g()\nf()\n";
        assert_eq!(unused(source), Vec::<String>::new());
    }

    #[test]
    fn a_name_bound_inside_a_lambda_of_a_class_is_not_a_local_of_the_lambda() {
        assert_eq!(
            unused("class C:\n    x = lambda: (e := 1)\n    x\nC\n"),
            Vec::<String>::new()
        );
        assert_eq!(unused("lambda: (e := 1)\n"), ["e"]);
    }

    #[test]
    fn the_name_of_a_handler_gives_way_to_what_it_replaced() {
        let source = "e = 1\ntry: pass\nexcept A as e: pass\ne\n";
        assert!(matches!(targets(source, "e")[..], [Target::Binding(_)]));
        let bare = "try: pass\nexcept A as e: pass\ne\n";
        assert_eq!(targets(bare, "e"), [Target::Undefined]);
        let caught = "try: pass\nexcept e as e: pass\n";
        assert!(matches!(targets(caught, "e")[..], [Target::Binding(_)]));
    }

    #[test]
    fn a_name_can_be_looked_up_as_of_a_read_and_as_of_a_later_byte() {
        let source = "a = 1\nprint(a)\ndel a\n";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        let read = ast
            .nodes()
            .find(|node| ast.range(*node).start == source.find("a)").unwrap_or_default())
            .map(Place::file);
        let read = read.unwrap_or_else(|| panic!("no read in {source}"));
        let trees = (&semantic, &ast);
        assert!(matches!(linear.named(trees, read, "a"), Target::Binding(_)));
        assert_eq!(linear.named(trees, read, "str"), Target::Builtin);
        assert_eq!(
            linear.named_after(trees, (read, source.len()), "a"),
            Target::Undefined
        );
    }

    #[test]
    fn a_name_looked_up_after_a_statement_misses_the_class_that_ends_with_it() {
        let source = "class A:\n    class B: pass";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        let after = |name: &str, looked_up: &str| {
            let class = ast.of_kind(NodeType::ClassDef).find(|class| {
                ast.function_name(*class).is_none() && ast.text(ast.range(*class)).starts_with(name)
            });
            let class = class.unwrap_or_else(|| panic!("no {name}"));
            linear.named_after(
                (&semantic, &ast),
                (Place::file(class), source.len()),
                looked_up,
            )
        };
        assert_eq!(after("class B", "A"), Target::Undefined);
        assert!(matches!(after("class B", "B"), Target::Binding(_)));
        assert!(matches!(after("class A", "A"), Target::Binding(_)));
    }

    #[test]
    fn a_place_has_the_turn_of_the_deferred_body_that_holds_it() {
        let source = "def f():\n    def g(): a\n    b\ndef h(): c\nd = lambda: e\ni\n";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let linear = semantic.linear(&ast);
        let mut turns: Vec<(usize, &str)> = semantic
            .references()
            .map(|(_, read)| {
                let turn = linear.turn((&semantic, &ast), read.place);
                (turn, semantic.name(read.name))
            })
            .collect();
        turns.sort_unstable();
        let order: Vec<&str> = turns.into_iter().map(|(_, name)| name).collect();
        assert_eq!(order, ["i", "b", "c", "a", "e"]);
    }

    #[test]
    fn an_import_after_an_annotation_replaces_it_but_not_a_builtin() {
        let replaces = |source: &str| {
            let Ok(ast) = Ast::read(source.into()) else {
                panic!("refused: {source}");
            };
            let semantic = Semantic::new(&ast, Dialect::module(14));
            let linear = semantic.linear(&ast);
            semantic
                .bindings()
                .filter(|(_, binding)| matches!(binding.kind, BindingKind::Import(_)))
                .any(|(id, _)| linear.replaces_a_binding(id))
        };
        assert!(replaces(
            "def f():\n    str: int\n    from builtins import str\n"
        ));
        assert!(!replaces("from builtins import str\n"));
    }
}
