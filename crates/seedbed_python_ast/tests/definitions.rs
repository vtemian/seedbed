#[cfg(test)]
mod tests {
    use seedbed_python_ast::Ast;

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn at(source: &str, marks: &[&str]) -> Vec<Option<String>> {
        let ast = read(source);
        let definitions = ast.definitions();
        marks
            .iter()
            .map(|mark| {
                let offset = source.find(mark).expect("the mark is in the source");
                let definition = definitions.innermost(offset)?;
                ast.dotted_name(definition)
            })
            .collect()
    }

    fn names(expected: &[Option<&str>]) -> Vec<Option<String>> {
        expected
            .iter()
            .map(|name| name.map(str::to_owned))
            .collect()
    }

    #[test]
    fn a_definition_runs_from_its_first_decorator_to_the_end_of_its_last_line() {
        let source = "# a\n@(d)  # b\n@e\ndef f():\n    pass  # c\n    # d\n# e\n";
        let found = at(source, &["# a", "@(d)", "# b", "# c", "# d", "# e"]);
        let f = Some("f");
        assert_eq!(found, names(&[None, f, f, f, None, None]));
    }

    #[test]
    fn the_innermost_definition_wins_and_the_outer_one_resumes_after_it() {
        let source = "class A:\n    x  # a\n    async def f(self):\n        def g():\n            pass  # b\n        pass  # c\n    y  # d\n    class B: pass  # e\nz  # f\n";
        let found = at(source, &["# a", "# b", "# c", "# d", "# e", "# f"]);
        let expected = [
            Some("A"),
            Some("A.f.g"),
            Some("A.f"),
            Some("A"),
            Some("A.B"),
            None,
        ];
        assert_eq!(found, names(&expected));
    }

    #[test]
    fn definitions_ending_on_one_line_close_together_with_any_line_end() {
        for end in ["\n", "\r\n", "\r"] {
            let source = ["def f():", "    def g():", "        pass  # a", "b  # b"].join(end);
            let found = at(&source, &["# a", "b  #", "# b"]);
            assert_eq!(found, names(&[Some("f.g"), None, None]), "{end:?}");
        }
    }

    #[test]
    fn a_definition_at_the_end_of_the_file_holds_its_last_comment() {
        let found = at("def f(): pass  # a", &["def", "# a"]);
        assert_eq!(found, names(&[Some("f"), Some("f")]));
    }
}
