#[cfg(test)]
mod tests {
    use seedbed_python::{Expr, NodeKind, Stmt};
    use seedbed_python_ast::{Ast, LineIndex};

    fn at(source: &[u8], offset: usize) -> (usize, usize) {
        let position = LineIndex::new(source).position(offset);
        (position.line, position.column)
    }

    #[test]
    fn every_line_end_starts_a_line() {
        let source = b"a\nb\r\nc\rd";
        let found: Vec<(usize, usize)> = (0..=source.len())
            .map(|offset| at(source, offset))
            .collect();
        assert_eq!(
            found,
            [
                (1, 1),
                (1, 2),
                (2, 1),
                (2, 2),
                (2, 3),
                (3, 1),
                (3, 2),
                (4, 1),
                (4, 2)
            ]
        );
    }

    #[test]
    fn line_one_starts_after_a_byte_order_mark() {
        let source = "\u{feff}x\ny".as_bytes();
        assert_eq!(at(source, 0), (1, 1));
        assert_eq!(at(source, 3), (1, 1));
        assert_eq!(at(source, 4), (1, 2));
        assert_eq!(at(source, 5), (2, 1));
    }

    #[test]
    fn a_column_counts_characters() {
        let source = "é = '日本𝒳' + x".as_bytes();
        assert_eq!(at(source, 2), (1, 2));
        assert_eq!(at(source, source.len() - 1), (1, 13));
    }

    #[test]
    fn a_column_far_along_a_line_counts_every_character_before_it() {
        let source = format!("\u{feff}{}\r\n{}", "é日𝒳a".repeat(100), "b𝒳".repeat(100));
        let index = LineIndex::new(source.as_bytes());
        let mut expected = (1, 1);
        for (offset, character) in source.char_indices().skip(1) {
            let position = index.position(offset);
            assert_eq!((position.line, position.column), expected, "{offset}");
            expected = match character {
                '\n' => (expected.0 + 1, 1),
                _ => (expected.0, expected.1 + 1),
            };
        }
        assert_eq!(index.position(source.len() + 1).column, 1);
    }

    #[test]
    fn an_empty_source_has_one_line() {
        assert_eq!(at(b"", 0), (1, 1));
        assert_eq!(at(b"\n", 1), (2, 1));
        assert_eq!(at(b"\r", 1), (2, 1));
    }

    #[test]
    fn a_byte_that_is_not_utf_8_still_has_a_position() {
        assert_eq!(at(b"x = \xff\n", 4), (1, 5));
    }

    #[test]
    fn a_range_gives_its_source_text() {
        let Ok(ast) = Ast::read("\u{feff}é = 'ü'\n".into()) else {
            panic!("refused");
        };
        let texts: Vec<&str> = ast.nodes().map(|id| ast.text(ast.range(id))).collect();
        assert_eq!(texts[1..], ["é = 'ü'", "é", "'ü'"]);
    }

    #[test]
    fn an_identifier_loses_blanks_and_joinings() {
        let Ok(ast) = Ast::read("import a . \\\n\t b\nc\n".into()) else {
            panic!("refused");
        };
        let names: Vec<String> = ast
            .nodes()
            .filter_map(|id| {
                if let NodeKind::Alias(alias) = ast.kind(id) {
                    return Some(ast.identifier(alias.name).into_owned());
                }
                if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(id)
                    && let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value)
                {
                    return Some(ast.identifier(*id).into_owned());
                }
                None
            })
            .collect();
        assert_eq!(names, ["a.b", "c"]);
    }
}
