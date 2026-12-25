#[cfg(test)]
mod tests {
    use seedbed_python::{NodeId, NodeKind, Stmt};
    use seedbed_python_ast::Ast;

    const SOURCE: &str = "\
x = 1
class Order:
    def save(self):
        total = 1
class Basket:
    field = 2
    def save(self):
        pass
    @register(option=3)
    async def load(self):
        class Row:
            def read(self):
                return 4
def outer():
    def inner():
        return lambda: 5
    class Caf\u{e9}:
        pass
";

    fn read(source: &str) -> Ast {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        ast
    }

    fn definitions(ast: &Ast) -> Vec<String> {
        ast.nodes().filter_map(|id| ast.dotted_name(id)).collect()
    }

    fn find(ast: &Ast, text: &str) -> NodeId {
        ast.nodes()
            .find(|id| ast.kind(*id).has_position() && ast.text(ast.range(*id)) == text)
            .unwrap_or_else(|| panic!("no node is {text}"))
    }

    fn enclosing(ast: &Ast, text: &str) -> Option<String> {
        ast.enclosing_dotted_name(find(ast, text))
    }

    #[test]
    fn a_definition_is_named_with_the_classes_and_functions_around_it() {
        for source in [SOURCE.to_owned(), SOURCE.replace('\n', "\r\n")] {
            let ast = read(&source);
            assert_eq!(
                definitions(&ast),
                [
                    "Order",
                    "Order.save",
                    "Basket",
                    "Basket.save",
                    "Basket.load",
                    "Basket.load.Row",
                    "Basket.load.Row.read",
                    "outer",
                    "outer.inner",
                    "outer.Caf\u{e9}",
                ]
            );
        }
    }

    #[test]
    fn any_node_is_named_by_the_definition_that_holds_it() {
        let ast = read(SOURCE);
        for (text, name) in [
            ("x = 1", None),
            ("1", None),
            ("total = 1", Some("Order.save")),
            ("field = 2", Some("Basket")),
            ("3", Some("Basket.load")),
            ("4", Some("Basket.load.Row.read")),
            ("5", Some("outer.inner")),
        ] {
            assert_eq!(enclosing(&ast, text).as_deref(), name, "{text}");
        }
        assert_eq!(ast.enclosing_dotted_name(ast.root()), None);
    }

    #[test]
    fn only_a_function_or_a_class_has_a_dotted_name() {
        let ast = read(SOURCE);
        assert_eq!(ast.dotted_name(ast.root()), None);
        assert_eq!(ast.dotted_name(find(&ast, "total = 1")), None);
        let method = ast
            .functions()
            .find(|id| matches!(ast.kind(*id), NodeKind::Stmt(Stmt::AsyncFunctionDef { .. })))
            .expect("an async method");
        assert_eq!(ast.dotted_name(method).as_deref(), Some("Basket.load"));
        assert_eq!(ast.enclosing_dotted_name(method).as_deref(), Some("Basket"));
    }
}
