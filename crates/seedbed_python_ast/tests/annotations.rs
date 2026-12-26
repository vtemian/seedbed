#[cfg(test)]
mod tests {
    use seedbed_python::{Expr, NodeId, NodeKind};
    use seedbed_python_ast::{Annotation, Ast};

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn quoted(ast: &Ast) -> Option<Annotation> {
        ast.nodes().find_map(|id| ast.quoted_annotation(id))
    }

    fn names(ast: &Ast) -> Vec<NodeId> {
        ast.nodes()
            .filter(|id| matches!(ast.kind(*id), NodeKind::Expr(Expr::Name { .. })))
            .collect()
    }

    fn found(source: &str) -> Vec<(String, String)> {
        let file = read(source);
        let annotation = quoted(&file).unwrap();
        let ast = annotation.ast();
        names(ast)
            .into_iter()
            .map(|id| {
                let name = ast.text(ast.range(id)).to_owned();
                (name, file.text(annotation.range(id)).to_owned())
            })
            .collect()
    }

    fn same(names: &[&str]) -> Vec<(String, String)> {
        names
            .iter()
            .map(|name| ((*name).to_owned(), (*name).to_owned()))
            .collect()
    }

    #[test]
    fn a_quoted_annotation_points_into_the_file() {
        let source = "é: \"list[Any] | None\" = 1\n";
        assert_eq!(found(source), same(&["list", "Any"]));
        let file = read(source);
        let annotation = quoted(&file).unwrap();
        let root = annotation.ast().root();
        assert_eq!(file.text(annotation.range(root)), "list[Any] | None");
        assert_eq!(annotation.range(root).start, source.find("list").unwrap());
        let parents: Vec<bool> = annotation
            .ast()
            .nodes()
            .map(|id| annotation.ast().parent(id).is_some())
            .collect();
        assert_eq!(parents, [false, true, true, true, true]);
    }

    #[test]
    fn blanks_newlines_and_comments_are_allowed_around_and_inside() {
        assert_eq!(found("x: '  Any '\n"), same(&["Any"]));
        assert_eq!(
            found("x: '''\r\n  Any |\r\n B # c\r\n'''\n"),
            same(&["Any", "B"])
        );
        assert_eq!(found("x: r'Any'\n"), same(&["Any"]));
    }

    #[test]
    fn an_escape_maps_to_its_source() {
        let source = "x: 'a | \\x41ny | b\\u00e9 | c'\n";
        let expected = [
            ("a", "a"),
            ("Any", "\\x41ny"),
            ("bé", "b\\u00e9"),
            ("c", "c"),
        ];
        let expected = expected.map(|(name, text)| (name.to_owned(), text.to_owned()));
        assert_eq!(found(source), expected);
    }

    #[test]
    fn implicit_concatenation_is_one_annotation() {
        let source = "x: ('list[A' # c\n  'ny]' \"| B\")\n";
        let expected = [("list", "list"), ("Any", "A' # c\n  'ny"), ("B", "B")];
        let expected = expected.map(|(name, text)| (name.to_owned(), text.to_owned()));
        assert_eq!(found(source), expected);
    }

    #[test]
    fn a_quoted_name_inside_a_quoted_annotation_maps_through_both() {
        let file = read("x: \"list['Any']\"\n");
        let outer = quoted(&file).unwrap();
        let inner = quoted(outer.ast()).unwrap();
        let range = outer.place(inner.range(inner.ast().root()));
        assert_eq!(file.text(range), "Any");
        assert_eq!(range.start, 10);
    }

    #[test]
    fn text_that_is_not_one_expression_is_refused() {
        for text in [
            "''",
            "' '",
            "'a b'",
            "'a) + (b'",
            "'a)('",
            "'a)\\n(b'",
            "'a, b'",
            "'(a'",
            "'a = 1'",
            "'a: b'",
            "'# a'",
            "'$'",
            "'\"\\\\x\"'",
            "b'a'",
            "f'a'",
            "1",
        ] {
            let file = read(&format!("x: {text}\n"));
            let value = file.children(file.children(file.root()).next().unwrap());
            let annotation = value.last().unwrap();
            assert!(file.quoted_annotation(annotation).is_none(), "{text}");
        }
    }

    fn constants_answered(source: &str) -> Vec<bool> {
        let file = read(source);
        file.nodes()
            .filter(|id| file.constant(*id).is_some())
            .map(|id| file.quoted_annotation(id).is_some())
            .collect()
    }

    #[test]
    fn text_ending_in_a_backslash_is_refused() {
        for source in ["x: \"a\\\\\" = 1\n", "x: \"a |\\nb\\\\\"\n"] {
            assert!(!constants_answered(source).contains(&true), "{source}");
        }
    }

    #[test]
    fn a_backslash_ending_a_comment_or_joining_lines_is_allowed() {
        assert_eq!(found("x: 'Any # c\\\\'\n"), same(&["Any"]));
        assert_eq!(found("x: 'Any |\\\\\\n B'\n"), same(&["Any", "B"]));
    }

    #[test]
    fn a_piece_of_an_interpolated_string_is_not_an_annotation() {
        for source in [
            "f\"a\"\n",
            "t\"a\"\n",
            "f\"{z:int}\"\n",
            "t\"{z:int}\"\n",
            "'a' f'b'\n",
            "f\"{z=}\"\n",
            "f\"{z:'\\N{DIGIT ONE}a'}\"\n",
            "t\"{z:'\\N{DIGIT ONE}a'}\"\n",
        ] {
            let answered = constants_answered(source);
            assert!(!answered.is_empty(), "{source}");
            assert!(!answered.contains(&true), "{source}");
        }
        assert_eq!(constants_answered("f\"{'int'}\"\n"), [true]);
    }

    #[test]
    fn a_long_union_is_read() {
        let source = format!("x: '{}'\n", vec!["Any"; 20_000].join(" | "));
        let file = read(&source);
        let annotation = quoted(&file).unwrap();
        assert_eq!(names(annotation.ast()).len(), 20_000);
    }

    #[test]
    fn an_annotation_tells_whether_its_text_starts_indented() {
        let indented = |literal: &str| {
            let annotation = quoted(&read(&format!("x: {literal}\n")));
            annotation.map(|annotation| annotation.is_indented())
        };
        for literal in [r#"" int""#, r#""\tint""#, r#""""\n  int""""#] {
            assert_eq!(indented(literal), Some(true), "{literal}");
        }
        for literal in [r#"""" int""""#, r#""int ""#, r#""\nint""#, r#""(\n int)""#] {
            assert_eq!(indented(literal), Some(false), "{literal}");
        }
    }
}
