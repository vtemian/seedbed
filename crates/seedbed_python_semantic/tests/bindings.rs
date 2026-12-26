#[cfg(test)]
mod tests {
    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{
        BindingKind, DeclarationKind, Dialect, Import, ScopeKind, Semantic,
    };

    fn read(source: &str) -> (Ast, Semantic) {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        (ast, semantic)
    }

    fn found(source: &str) -> Vec<(String, BindingKind, ScopeKind)> {
        let (_, semantic) = read(source);
        semantic
            .bindings()
            .map(|(_, binding)| {
                let name = semantic.name(binding.name).to_owned();
                (name, binding.kind, semantic.scope(binding.scope).kind)
            })
            .collect()
    }

    fn check(source: &str, expected: &[(&str, BindingKind, ScopeKind)]) {
        let expected: Vec<_> = expected
            .iter()
            .map(|(name, kind, scope)| ((*name).to_owned(), *kind, *scope))
            .collect();
        assert_eq!(found(source), expected, "{source}");
    }

    #[test]
    fn every_target_binds_its_name() {
        use BindingKind::{
            AnnotatedAssignment, Assignment, AugmentedAssignment, Declaration, Deletion, For,
            NamedExpression, With,
        };
        use ScopeKind::Module;
        check(
            "a = b = 1\n",
            &[("a", Assignment, Module), ("b", Assignment, Module)],
        );
        check("a.b = c[d] = 1\n", &[]);
        check("a += 1\n", &[("a", AugmentedAssignment, Module)]);
        check("a: int\n", &[("a", Declaration, Module)]);
        check("(a): int\n", &[]);
        check("a: int = 1\n", &[("a", AnnotatedAssignment, Module)]);
        check("for a in b: pass\n", &[("a", For, Module)]);
        check("with b as a: pass\n", &[("a", With, Module)]);
        check(
            "del a, (b, c.d)\n",
            &[("a", Deletion, Module), ("b", Deletion, Module)],
        );
        check("if (a := 1): pass\n", &[("a", NamedExpression, Module)]);
    }

    #[test]
    fn an_unpacked_name_says_so() {
        let (_, semantic) = read("a, (b, *c) = d = 1\nfor e, f in g: pass\n");
        let unpacked: Vec<(&str, bool)> = semantic
            .bindings()
            .map(|(_, binding)| (semantic.name(binding.name), binding.unpacked))
            .collect();
        let expected = [
            ("a", true),
            ("b", true),
            ("c", true),
            ("d", false),
            ("e", true),
            ("f", true),
        ];
        assert_eq!(unpacked, expected);
    }

    #[test]
    fn definitions_parameters_and_type_parameters() {
        use BindingKind::{Class, Function, Parameter, TypeAlias, TypeParameter};
        use ScopeKind::{Lambda, Module, TypeParameters};
        check(
            "def f[T, *U, **V](a, /, b, *c, d, **e): pass\n",
            &[
                ("T", TypeParameter, TypeParameters),
                ("U", TypeParameter, TypeParameters),
                ("V", TypeParameter, TypeParameters),
                ("f", Function, Module),
                ("a", Parameter, ScopeKind::Function),
                ("b", Parameter, ScopeKind::Function),
                ("c", Parameter, ScopeKind::Function),
                ("d", Parameter, ScopeKind::Function),
                ("e", Parameter, ScopeKind::Function),
            ],
        );
        check("async def f(): pass\n", &[("f", Function, Module)]);
        check("lambda a: a\n", &[("a", Parameter, Lambda)]);
        check(
            "class C[T]: x = 1\n",
            &[
                ("T", TypeParameter, TypeParameters),
                ("x", BindingKind::Assignment, ScopeKind::Class),
                ("C", Class, Module),
            ],
        );
        check(
            "type X[T] = T\n",
            &[
                ("T", TypeParameter, TypeParameters),
                ("X", TypeAlias, Module),
            ],
        );
    }

    #[test]
    fn match_patterns_capture_names() {
        let source = "match v:\n  case [a, *b] | {'k': a, **b}: pass\n  case C(x=c) as d: pass\n  case _: pass\n";
        let names: Vec<_> = found(source).into_iter().map(|found| found.0).collect();
        assert_eq!(names, ["a", "b", "a", "b", "c", "d"]);
        assert!(
            found(source)
                .iter()
                .all(|found| found.1 == BindingKind::MatchCapture)
        );
    }

    #[test]
    fn a_handler_unbinds_its_name_at_its_end() {
        use BindingKind::{Assignment, ExceptHandler, HandlerEnd};
        use ScopeKind::Module;
        check(
            "try: pass\nexcept E as e: a = e\n",
            &[
                ("e", ExceptHandler, Module),
                ("a", Assignment, Module),
                ("e", HandlerEnd, Module),
            ],
        );
    }

    #[test]
    fn a_walrus_in_a_comprehension_binds_in_the_function_around_it() {
        use BindingKind::{Comprehension, Function, NamedExpression};
        check(
            "def f(): [[(a := b) for b in c] for c in d]\n",
            &[
                ("f", Function, ScopeKind::Module),
                ("c", Comprehension, ScopeKind::Comprehension),
                ("b", Comprehension, ScopeKind::Comprehension),
                ("a", NamedExpression, ScopeKind::Function),
            ],
        );
        check(
            "[(a := b) for b in c]\n",
            &[
                ("b", Comprehension, ScopeKind::Comprehension),
                ("a", NamedExpression, ScopeKind::Module),
            ],
        );
    }

    #[test]
    fn global_and_nonlocal_move_a_binding() {
        let source =
            "def f():\n  x = 1\n  def g():\n    x = 2\n    nonlocal x\n    y = 3\n    global y\n";
        let (_, semantic) = read(source);
        let places: Vec<(&str, ScopeKind, ScopeKind, bool)> = semantic
            .bindings()
            .map(|(_, binding)| {
                (
                    semantic.name(binding.name),
                    semantic.scope(binding.scope).kind,
                    semantic.scope(binding.written_in).kind,
                    binding.scope == binding.written_in,
                )
            })
            .collect();
        let expected = [
            ("f", ScopeKind::Module, ScopeKind::Module, true),
            ("x", ScopeKind::Function, ScopeKind::Function, true),
            ("g", ScopeKind::Function, ScopeKind::Function, true),
            ("x", ScopeKind::Function, ScopeKind::Function, false),
            ("y", ScopeKind::Module, ScopeKind::Function, false),
        ];
        assert_eq!(places, expected);
        let declared: Vec<_> = semantic
            .declarations()
            .map(|declaration| (semantic.name(declaration.name), declaration.kind))
            .collect();
        let expected = [
            ("x", DeclarationKind::Nonlocal),
            ("y", DeclarationKind::Global),
        ];
        assert_eq!(declared, expected);
        check(
            "global x\nx = 1\n",
            &[("x", BindingKind::Assignment, ScopeKind::Module)],
        );
    }

    #[test]
    fn an_import_keeps_its_target() {
        let source = "import a . b.c, d.e as f\nfrom ..g import h as i, j\nfrom . import k\nfrom l.m import *\n";
        let (_, semantic) = read(source);
        let imports: Vec<(&str, &Import)> = semantic
            .bindings()
            .filter_map(|(_, binding)| {
                let BindingKind::Import(id) = binding.kind else {
                    return None;
                };
                Some((semantic.name(binding.name), semantic.import(id)))
            })
            .collect();
        let member = |level, module: Option<&str>, name: &str| Import::Member {
            level,
            module: module.map(str::to_owned),
            name: name.to_owned(),
        };
        let expected = [
            (
                "a",
                &Import::Module {
                    path: "a.b.c".to_owned(),
                    renamed: false,
                },
            ),
            (
                "f",
                &Import::Module {
                    path: "d.e".to_owned(),
                    renamed: true,
                },
            ),
            ("i", &member(2, Some("g"), "h")),
            ("j", &member(2, Some("g"), "j")),
            ("k", &member(1, None, "k")),
        ];
        assert_eq!(imports, expected);
        let stars: Vec<_> = semantic
            .star_imports()
            .map(|star| (star.level, star.module.as_deref()))
            .collect();
        assert_eq!(stars, [(0, Some("l.m"))]);
    }

    #[test]
    fn a_private_name_is_mangled_with_its_class() {
        let source = "class _C:\n  __a = 1\n  def __m(self, __p): __l = __d__\n  import __i.j\n__o = 1\nclass __:\n  __n = 1\nclass D[__T](__U): pass\n";
        let names: Vec<_> = found(source).into_iter().map(|found| found.0).collect();
        let expected = [
            "_C__a", "_C__m", "self", "_C__p", "_C__l", "_C__i", "_C", "__o", "__n", "__", "_D__T",
            "D",
        ];
        assert_eq!(names, expected);
        let (ast, semantic) = read(source);
        let (_, first) = semantic.bindings().next().unwrap();
        assert_eq!(ast.text(first.range), "__a");
        let last = semantic.references().last().unwrap().1;
        assert_eq!(semantic.name(last.name), "__U");
    }

    #[test]
    fn a_member_is_found_under_every_name_it_is_imported_as() {
        let (_, semantic) = read(
            "from typing import List as L, Set\nimport typing as T\nfrom q import Dict\ndef f():\n    from typing_extensions import List\n",
        );
        let typing = ["typing", "typing_extensions"];
        assert!(semantic.imports_member("L", &typing, "List"));
        assert!(semantic.imports_member("List", &typing, "List"));
        assert!(semantic.imports_member("Set", &typing, "Set"));
        assert!(!semantic.imports_member("Set", &typing, "List"));
        assert!(!semantic.imports_member("T", &typing, "typing"));
        assert!(!semantic.imports_member("Dict", &typing, "Dict"));
    }
}
