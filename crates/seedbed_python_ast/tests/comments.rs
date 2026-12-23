#[cfg(test)]
mod tests {
    use seedbed_python_ast::{Ast, Comment, Placement};

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn only(ast: &Ast) -> Comment<'_> {
        let mut found = ast.comments();
        assert_eq!(found.len(), 1);
        found.remove(0)
    }

    #[test]
    fn a_comment_has_its_text_range_and_line() {
        let ast = read("a = '#'\r\n\r# é\nb  # c \n");
        let found: Vec<(&str, usize)> = ast
            .comments()
            .iter()
            .map(|comment| {
                assert_eq!(comment.text, ast.text(comment.range));
                (comment.text, comment.line)
            })
            .collect();
        assert_eq!(found, [("# é", 3), ("# c ", 4)]);
    }

    #[test]
    fn a_comment_is_on_its_own_line_or_trails_code() {
        let source =
            "# a\nif x:  # b\n\t # c\n    y = '''\n  '''  # d\n    z = 1 + \\\n  2  # e\n# f";
        let ast = read(source);
        let own: Vec<&str> = ast
            .comments()
            .iter()
            .filter(|comment| comment.placement == Placement::OwnLine)
            .map(|comment| comment.text)
            .collect();
        assert_eq!(own, ["# a", "# c", "# f"]);
        assert_eq!(ast.comments().len(), 6);
    }

    #[test]
    fn a_comment_knows_when_it_is_inside_brackets() {
        let ast = read("f(  # a\n    # b\n    [1],  # c\n)  # d\nf'''{x  # e\n}'''  # f\n");
        let inside: Vec<&str> = ast
            .comments()
            .iter()
            .filter(|comment| comment.in_brackets)
            .map(|comment| comment.text)
            .collect();
        assert_eq!(inside, ["# a", "# b", "# c", "# e"]);
    }

    #[test]
    fn a_shebang_opens_line_one() {
        assert!(only(&read("#!/usr/bin/env python\n")).shebang);
        assert!(only(&read("\u{feff}#!/usr/bin/env python\n")).shebang);
        assert!(!only(&read(" #!/usr/bin/env python\n")).shebang);
        assert!(!only(&read("\n#!/usr/bin/env python\n")).shebang);
        assert!(!only(&read("# !\n")).shebang);
    }

    #[test]
    fn a_comment_after_a_byte_order_mark_is_on_line_one() {
        let ast = read("\u{feff}  # a\n");
        let comment = only(&ast);
        assert_eq!(comment.line, 1);
        assert!(comment.placement == Placement::OwnLine);
    }
}
