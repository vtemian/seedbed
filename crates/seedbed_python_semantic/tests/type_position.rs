#[cfg(test)]
mod tests {
    use seedbed_python_ast::{Ast, NodeType};
    use seedbed_python_semantic::{Dialect, Place, Semantic};

    fn in_type_definition(source: &str) -> Vec<bool> {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(10));
        ast.of_kind(NodeType::Call)
            .map(|call| semantic.in_type_definition(Place::file(call)))
            .collect()
    }

    #[test]
    fn a_call_in_an_annotation_is_in_a_type_definition() {
        assert_eq!(in_type_definition("x: f() = g()\n"), [true, false]);
        assert_eq!(
            in_type_definition("def h(a: f()) -> g(): i()\n"),
            [true, false, true]
        );
        let annotated = "from typing import Annotated\nx: Annotated[int, f()]\n";
        assert_eq!(in_type_definition(annotated), [false]);
    }
    #[test]
    fn a_call_in_the_slice_of_a_generic_is_in_a_type_definition() {
        assert_eq!(in_type_definition("list[f(g())]()\n"), [false, true, false]);
        let foreign = "from other import Literal\nx: Literal[f()]\n";
        assert_eq!(in_type_definition(foreign), [true]);
        let literal = "from typing import Literal\nx: list[Literal[f()]]\n";
        assert_eq!(in_type_definition(literal), [true]);
        let runtime = "from typing import Literal\nLiteral[f(), list[g()]]\n";
        assert_eq!(in_type_definition(runtime), [false, true]);
        let fields = "from typing import TypedDict\nx: TypedDict[{f(): g()}]\n";
        assert_eq!(in_type_definition(fields), [false, true]);
    }

    #[test]
    fn a_class_base_holds_types_only_in_a_known_generic() {
        let unknown = "from other import Foo\nclass C(Foo[f()]): pass\n";
        assert_eq!(in_type_definition(unknown), [false]);
        let known = "class C(list[f()]): pass\n";
        assert_eq!(in_type_definition(known), [true]);
        let nested = "from other import Foo\nclass C(Foo[f(), list[g()]]): pass\n";
        assert_eq!(in_type_definition(nested), [false, true]);
        let inner = "from other import Foo\nclass C(list[f(), Foo[g()]]): pass\n";
        assert_eq!(in_type_definition(inner), [true, true]);
        let deferred = "def h():\n    class C(Foo[f()]): pass\nfrom typing import List as Foo\n";
        assert_eq!(in_type_definition(deferred), [true]);
    }

    #[test]
    fn a_text_in_an_unknown_class_base_is_no_annotation() {
        let quoted = |source: &str| {
            let Ok(ast) = Ast::read(source.into()) else {
                panic!("refused: {source}");
            };
            let semantic = Semantic::new(&ast, Dialect::module(10));
            semantic.quoted().count()
        };
        assert_eq!(quoted("class C(Foo[\"Bar\"]): pass\n"), 0);
        assert_eq!(quoted("class C(list[\"Bar\"]): pass\n"), 1);
        assert_eq!(quoted("class C(Foo[list[\"Bar\"]]): pass\n"), 1);
    }
}
