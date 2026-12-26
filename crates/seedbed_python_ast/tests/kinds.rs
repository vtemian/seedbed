#[cfg(test)]
mod tests {
    use seedbed_python::NodeId;
    use seedbed_python_ast::{Ast, NodeType};

    const SOURCE: &str = include_str!("../resources/index.py");

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn numbers<I: Iterator<Item = NodeId>>(nodes: I) -> Vec<u32> {
        nodes.map(|node| node.0).collect()
    }

    fn walked(ast: &Ast, kinds: &[NodeType]) -> Vec<u32> {
        numbers(
            ast.nodes()
                .filter(|node| kinds.contains(&NodeType::of(ast.kind(*node)))),
        )
    }

    fn texts(ast: &Ast, kinds: &[NodeType]) -> Vec<String> {
        ast.of_kinds(kinds)
            .map(|node| ast.text(ast.range(node)).to_owned())
            .collect()
    }

    #[test]
    fn one_kind_gives_what_a_walk_finds_in_the_same_order() {
        let ast = read(SOURCE);
        let mut total = 0;
        for kind in NodeType::ALL {
            let found = numbers(ast.of_kind(kind));
            assert_eq!(found, walked(&ast, &[kind]), "{kind:?}");
            total += found.len();
        }
        assert_eq!(total, ast.nodes().count());
    }

    #[test]
    fn every_kind_has_its_own_place_in_the_list() {
        for (at, kind) in NodeType::ALL.into_iter().enumerate() {
            let same = NodeType::ALL.iter().filter(|other| **other == kind);
            assert_eq!(same.count(), 1, "{at} {kind:?}");
        }
    }

    #[test]
    fn several_kinds_come_in_depth_first_order() {
        let ast = read(SOURCE);
        assert_eq!(numbers(ast.of_kinds(&NodeType::ALL)), numbers(ast.nodes()));
        let ast = read("f(a.b, 1)\nc = g(d)\n");
        let kinds = [NodeType::Name, NodeType::Call, NodeType::Attribute];
        assert_eq!(
            texts(&ast, &kinds),
            ["f(a.b, 1)", "f", "a.b", "a", "c", "g(d)", "g", "d"]
        );
    }

    #[test]
    fn a_kind_named_twice_or_not_there_adds_nothing() {
        let ast = read("a = b\n");
        assert_eq!(
            texts(&ast, &[NodeType::Name, NodeType::Name, NodeType::Call]),
            ["a", "b"]
        );
        assert_eq!(ast.of_kinds(&[]).count(), 0);
        assert_eq!(ast.of_kind(NodeType::Call).count(), 0);
    }

    #[test]
    fn nodes_the_parser_gave_up_on_are_left_out() {
        let ast = read("(a, b)\n");
        let kept = ast.tree().nodes.iter();
        let kept = kept.filter(|node| NodeType::of(&node.kind) == NodeType::Name);
        assert!(kept.count() >= ast.of_kind(NodeType::Name).count());
        assert_eq!(texts(&ast, &[NodeType::Name]), ["a", "b"]);
    }
}
