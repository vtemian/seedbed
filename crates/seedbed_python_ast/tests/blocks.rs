#[cfg(test)]
mod tests {
    use seedbed_python::NodeId;
    use seedbed_python_ast::Ast;

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn blocks(ast: &Ast, id: NodeId) -> Vec<(&'static str, Vec<&str>)> {
        ast.blocks(id)
            .iter()
            .map(|block| {
                let statements = block.statements.iter();
                let texts = statements.map(|id| ast.text(ast.range(*id))).collect();
                (block.name.name(), texts)
            })
            .collect()
    }

    fn first(source: &str) -> Vec<(&'static str, Vec<String>)> {
        let ast = read(source);
        let statement = ast.children(ast.root()).next().unwrap();
        blocks(&ast, statement)
            .into_iter()
            .map(|(name, texts)| (name, texts.into_iter().map(str::to_owned).collect()))
            .collect()
    }

    fn named(name: &'static str, texts: &[&str]) -> (&'static str, Vec<String>) {
        (name, texts.iter().map(|text| (*text).to_owned()).collect())
    }

    #[test]
    fn a_decorated_statement_starts_at_its_first_at_sign() {
        let ast = read("x @ y\n@ (\n  a @ b\n)\n@c\ndef f(): pass\n@d\nclass C: pass\n");
        let starts: Vec<usize> = ast
            .children(ast.root())
            .map(|id| ast.statement_start(id))
            .collect();
        assert_eq!(starts, [0, 6, 37]);
    }

    #[test]
    fn a_try_gives_every_list_in_source_order() {
        for star in ["", "*"] {
            let source = format!(
                "try:\n  a\n  b\nexcept{star} E:\n  c\nexcept{star} F as f:\n  d; e\nelse:\n  g\nfinally:\n  h\n"
            );
            assert_eq!(
                first(&source),
                [
                    named("body", &["a", "b"]),
                    named("handler", &["c"]),
                    named("handler", &["d", "e"]),
                    named("orelse", &["g"]),
                    named("finalbody", &["h"])
                ]
            );
        }
    }

    #[test]
    fn a_match_gives_one_list_per_case() {
        assert_eq!(
            first("match x:\n  case 1:\n    a\n    b\n  case _ if y: c\n"),
            [named("case", &["a", "b"]), named("case", &["c"])]
        );
    }

    #[test]
    fn a_missing_part_gives_no_list() {
        assert_eq!(first("if x:\n  a\n"), [named("body", &["a"])]);
        assert_eq!(
            first("try:\n  a\nfinally:\n  b\n"),
            [named("body", &["a"]), named("finalbody", &["b"])]
        );
        assert_eq!(first("a = lambda: b\n"), []);
    }

    #[test]
    fn every_compound_statement_gives_its_lists() {
        let body = [named("body", &["a"])];
        for head in [
            "def f():",
            "async def f():",
            "class C:",
            "with x:",
            "async with x:",
        ] {
            assert_eq!(first(&format!("{head}\n  a\n")), body, "{head}");
        }
        let both = [named("body", &["a"]), named("orelse", &["b"])];
        for head in ["if x:", "for x in y:", "async for x in y:", "while x:"] {
            assert_eq!(first(&format!("{head}\n  a\nelse:\n  b\n")), both, "{head}");
        }
    }

    #[test]
    fn a_handler_list_belongs_to_the_handler_and_comes_once() {
        let ast = read("try:\n  a\nexcept E:\n  b\nmatch x:\n  case 1: c\n");
        let all: Vec<(&str, &str)> = ast
            .nodes()
            .flat_map(|id| ast.blocks(id))
            .map(|block| {
                let owner = ast.text(ast.range(block.owner));
                (block.name.name(), owner.lines().next().unwrap())
            })
            .collect();
        assert_eq!(
            all,
            [
                ("body", "try:"),
                ("body", "try:"),
                ("handler", "except E:"),
                ("case", "case 1: c")
            ]
        );
    }

    #[test]
    fn an_empty_module_has_no_list() {
        let ast = read("# a\n");
        assert_eq!(blocks(&ast, ast.root()), []);
    }
}
