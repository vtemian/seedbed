#[cfg(test)]
mod tests {
    use seedbed_python::{LexError, NodeId, ParseError};
    use seedbed_python_ast::{Ast, Field, SyntaxError};

    const SOURCE: &str = include_str!("../resources/index.py");
    const NODES: &str = include_str!("../resources/index.txt");

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn first_line(ast: &Ast, id: NodeId) -> &str {
        if !ast.kind(id).has_position() {
            return "-";
        }
        ast.text(ast.range(id)).lines().next().unwrap()
    }

    fn depth(ast: &Ast, id: NodeId) -> usize {
        let mut depth = 0;
        let mut current = id;
        while let Some(parent) = ast.parent(current) {
            depth += 1;
            current = parent;
        }
        depth
    }

    fn find(ast: &Ast, text: &str) -> NodeId {
        ast.nodes()
            .find(|id| ast.kind(*id).has_position() && ast.text(ast.range(*id)) == text)
            .unwrap()
    }

    fn enclosing(ast: &Ast, text: &str) -> (String, String, String) {
        let id = find(ast, text);
        let name =
            |found: Option<NodeId>| found.map_or("-", |found| first_line(ast, found)).to_owned();
        (
            name(ast.enclosing_statement(id)),
            name(ast.enclosing_function(id)),
            name(ast.enclosing_class(id)),
        )
    }

    fn row(statement: &str, function: &str, class: &str) -> (String, String, String) {
        (statement.to_owned(), function.to_owned(), class.to_owned())
    }

    #[test]
    fn every_node_has_its_parent_and_field_in_depth_first_order() {
        let ast = read(SOURCE);
        let found: Vec<String> = ast
            .nodes()
            .map(|id| {
                let field = ast.field(id).map_or("root", Field::name);
                format!("{} {field} {}", depth(&ast, id), first_line(&ast, id))
            })
            .collect();
        let expected: Vec<&str> = NODES.lines().collect();
        assert_eq!(found, expected);
    }

    #[test]
    fn children_and_parents_agree() {
        let ast = read(SOURCE);
        let mut children = 0;
        for parent in ast.nodes() {
            for child in ast.children(parent) {
                assert_eq!(ast.parent(child).map(|id| id.0), Some(parent.0));
                children += 1;
            }
        }
        assert_eq!(children + 1, ast.nodes().count());
    }

    #[test]
    fn a_node_knows_what_encloses_it() {
        let ast = read(SOURCE);
        let class = "class Shelf(Base):";
        let method = "def total(self, *items, scale=2):";
        assert_eq!(enclosing(&ast, "Base"), row(class, "-", class));
        assert_eq!(
            enclosing(&ast, "item > 0"),
            row(
                "return sum(item * scale for item in items if item > 0)",
                method,
                class
            )
        );
        assert_eq!(
            enclosing(&ast, "await source()"),
            row("return await source()", "async def load(source):", "-")
        );
        assert_eq!(enclosing(&ast, "import os"), row("import os", "-", "-"));
        assert!(ast.enclosing_statement(ast.root()).is_none());
    }

    #[test]
    fn a_definition_is_enclosed_by_the_outer_one() {
        let ast = read("def outer():\n    def inner(): pass\n");
        assert_eq!(
            enclosing(&ast, "def inner(): pass"),
            row("def inner(): pass", "def outer():", "-")
        );
    }

    #[test]
    fn what_is_written_on_a_definition_belongs_to_it() {
        let ast = read(
            "class K:\n    @deco(S.A)\n    def m(self, x=S.B) -> S.C: pass\nclass D(S.D, k=S.E): pass\n",
        );
        let method = "def m(self, x=S.B) -> S.C: pass";
        for written in ["S.A", "S.B", "S.C"] {
            assert_eq!(enclosing(&ast, written), row(method, method, "class K:"));
        }
        let class = "class D(S.D, k=S.E): pass";
        for written in ["S.D", "S.E"] {
            assert_eq!(enclosing(&ast, written), row(class, "-", class));
        }
    }

    #[test]
    fn a_node_the_walk_does_not_reach_does_not_exist() {
        let ast = read("a[0].b = 1\n(yield) if x else y\n");
        let reached: Vec<u32> = ast.nodes().map(|id| id.0).collect();
        let arena = u32::try_from(ast.tree().nodes.len()).unwrap();
        let lost: Vec<NodeId> = (0..arena)
            .filter(|id| !reached.contains(id))
            .map(NodeId)
            .collect();
        assert!(!lost.is_empty());
        for id in lost {
            assert!(!ast.contains(id));
            assert!(ast.parent(id).is_none());
            assert_eq!(ast.children(id).count(), 0);
        }
    }

    #[test]
    fn a_reached_node_has_its_depth_first_position() {
        let ast = read("a[0].b = 1\n(yield) if x else y\n");
        let found: Vec<Option<usize>> = ast.nodes().map(|id| ast.position(id)).collect();
        let expected: Vec<Option<usize>> = (0..ast.nodes().count()).map(Some).collect();
        assert_eq!(found, expected);
        let arena = u32::try_from(ast.tree().nodes.len()).unwrap();
        assert!(
            (0..=arena)
                .map(NodeId)
                .filter(|id| !ast.contains(*id))
                .all(|id| ast.position(id).is_none())
        );
    }

    #[test]
    fn functions_come_in_depth_first_order_with_their_names() {
        let ast = read(SOURCE);
        let names: Vec<_> = ast
            .functions()
            .filter_map(|id| ast.function_name(id))
            .collect();
        assert_eq!(names, ["total", "load"]);
        assert_eq!(ast.function_name(ast.root()), None);
    }

    #[test]
    fn definitions_and_lambdas_open_a_scope() {
        let ast = read("def f(): pass\nasync def g(): pass\nclass C: pass\nlambda: 0\nx\n");
        let opening: Vec<&str> = ast
            .nodes()
            .filter(|id| ast.opens_scope(*id))
            .map(|id| ast.text(ast.range(id)))
            .collect();
        assert_eq!(
            opening,
            [
                "def f(): pass",
                "async def g(): pass",
                "class C: pass",
                "lambda: 0"
            ]
        );
    }

    fn sole_orelse_ifs(source: &str) -> usize {
        let ast = read(source);
        ast.nodes()
            .filter(|id| {
                ast.parent(*id)
                    .is_some_and(|parent| ast.is_sole_orelse_if(parent, *id))
            })
            .count()
    }

    #[test]
    fn only_an_if_alone_in_the_else_of_an_if_counts_as_elif() {
        assert_eq!(sole_orelse_ifs("if a: pass\nelif b: pass\n"), 1);
        assert_eq!(sole_orelse_ifs("if a: pass\nelse:\n    if b: pass\n"), 1);
        assert_eq!(
            sole_orelse_ifs("if a: pass\nelse:\n    if b: pass\n    c\n"),
            0
        );
        assert_eq!(sole_orelse_ifs("if a:\n    if b: pass\n"), 0);
        assert_eq!(sole_orelse_ifs("while a: pass\nelse:\n    if b: pass\n"), 0);
    }

    #[test]
    fn a_long_flat_chain_and_a_long_elif_chain_are_walked() {
        let ast = read(&format!("x{}\n", " + x".repeat(50_000)));
        assert_eq!(ast.nodes().count(), 100_003);
        let ast = read(&format!("if a: pass\n{}", "elif a: pass\n".repeat(700)));
        assert_eq!(ast.functions().count(), 0);
    }

    #[test]
    fn a_refused_file_gives_back_its_source_and_the_error() {
        let Err(failure) = Ast::read("x = 1\ny = = 2\n".into()) else {
            panic!("accepted");
        };
        assert_eq!(failure.source, b"x = 1\ny = = 2\n");
        assert_eq!(failure.error.offset(), 6);
        assert!(matches!(
            failure.error,
            SyntaxError::Parse(ParseError::InvalidSyntax { .. })
        ));

        let Err(failure) = Ast::read(b"x = \xff\n".to_vec()) else {
            panic!("accepted");
        };
        assert_eq!(failure.error.offset(), 4);
        assert!(matches!(
            failure.error,
            SyntaxError::Lex(LexError::UnexpectedByte { .. })
        ));

        let nested = |n| format!("{}x{}\n", "(".repeat(n), ")".repeat(n));
        assert!(Ast::read(nested(60).into()).is_ok());
        let Err(failure) = Ast::read(nested(61).into()) else {
            panic!("accepted");
        };
        assert!(matches!(
            failure.error,
            SyntaxError::Parse(ParseError::TooDeep { .. })
        ));
    }
}
