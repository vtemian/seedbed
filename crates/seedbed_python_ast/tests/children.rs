#[cfg(test)]
mod tests {
    use seedbed_python::{Mod, NodeId, NodeKind};
    use seedbed_python_ast::{Ast, Field};

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn only(ast: &Ast, parent: NodeId) -> NodeId {
        let found: Vec<NodeId> = ast.children(parent).collect();
        assert_eq!(found.len(), 1);
        found[0]
    }

    fn statement(ast: &Ast) -> NodeId {
        only(ast, ast.root())
    }

    fn fields(ast: &Ast, parent: NodeId) -> Vec<(&'static str, &str)> {
        ast.children(parent)
            .map(|child| {
                let field = ast.field(child).map_or("", Field::name);
                (field, ast.text(ast.range(child)))
            })
            .collect()
    }

    #[test]
    fn a_call_gives_its_children_in_field_order() {
        let ast = read("x = f(a, b=1)\n");
        let assign = statement(&ast);
        assert!(ast.field(assign) == Some(Field::Body));
        assert_eq!(
            fields(&ast, assign),
            [("targets", "x"), ("value", "f(a, b=1)")]
        );
        let call = ast.children(assign).last().unwrap();
        assert_eq!(
            fields(&ast, call),
            [("func", "f"), ("args", "a"), ("keywords", "b=1")]
        );
        let keyword = ast.children(call).last().unwrap();
        assert_eq!(fields(&ast, keyword), [("value", "1")]);
    }

    #[test]
    fn a_dict_skips_the_missing_key_of_an_unpacking() {
        let ast = read("{a: b, **c, d: e}\n");
        let dict = only(&ast, statement(&ast));
        assert_eq!(
            fields(&ast, dict),
            [
                ("keys", "a"),
                ("keys", "d"),
                ("values", "b"),
                ("values", "c"),
                ("values", "e")
            ]
        );
    }

    #[test]
    fn arguments_skip_missing_keyword_defaults() {
        let ast = read("lambda a, /, b=1, *c, d, e=2, **f: g\n");
        let lambda = only(&ast, statement(&ast));
        let arguments = ast.children(lambda).next().unwrap();
        assert_eq!(
            fields(&ast, arguments),
            [
                ("posonlyargs", "a"),
                ("args", "b"),
                ("vararg", "c"),
                ("kwonlyargs", "d"),
                ("kwonlyargs", "e"),
                ("kw_defaults", "2"),
                ("kwarg", "f"),
                ("defaults", "1")
            ]
        );
    }

    #[test]
    fn absent_optional_fields_give_no_child() {
        let ast = read("a[:b]\n");
        let subscript = only(&ast, statement(&ast));
        let slice = ast.children(subscript).last().unwrap();
        assert_eq!(fields(&ast, slice), [("upper", "b")]);
        let ast = read("pass\n");
        assert_eq!(fields(&ast, statement(&ast)), []);
    }

    #[test]
    fn a_node_list_is_read_as_a_slice() {
        let ast = read("a\nb\n");
        let NodeKind::Mod(Mod::Module { body, .. }) = ast.kind(ast.root()) else {
            panic!("no module");
        };
        let listed: Vec<&str> = ast
            .list(*body)
            .iter()
            .map(|node| ast.text(ast.range(*node)))
            .collect();
        assert_eq!(listed, ["a", "b"]);
    }
}
