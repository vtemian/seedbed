#[cfg(test)]
mod tests {
    use seedbed_python::TokenKind;
    use seedbed_python_ast::Ast;

    #[test]
    fn the_text_of_each_literal_piece_of_an_interpolated_string_is_decoded() {
        let source = "x = 'a\\tb' rf'\\c{{{y}d' f'\\x41{z:>2}'\n";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let texts: Vec<String> = ast
            .tokens()
            .iter()
            .filter(|token| matches!(token.kind, TokenKind::String | TokenKind::FstringMiddle))
            .map(|token| ast.literal_text(token.range).into_owned())
            .collect();
        assert_eq!(texts, ["a\tb", "\\c{", "d", "A", ">2"]);
    }
}
