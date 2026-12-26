#[cfg(test)]
mod tests {
    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{Dialect, Semantic};

    fn defers(source: &str, dialect: Dialect) -> bool {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        Semantic::new(&ast, dialect).defers_annotations()
    }

    #[test]
    fn annotations_are_deferred_by_the_version_or_by_the_future_import() {
        assert!(!defers("x = 1\n", Dialect::module(10)));
        assert!(defers("x = 1\n", Dialect::module(14)));
        let future = "from __future__ import annotations\n";
        assert!(defers(future, Dialect::module(10)));
    }
}
