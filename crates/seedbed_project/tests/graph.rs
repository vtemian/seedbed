#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use seedbed_project::{
        Config, FileFacts, ImportEdge, ImportGraph, ModuleId, ModuleRoots, ProjectIndex,
        SourceFile, discover, read_file,
    };
    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{Annotations, Semantic};

    fn facts(folder: &Path, file: &SourceFile, roots: &ModuleRoots) -> FileFacts {
        let source = read_file(&folder.join(&file.path)).expect("the file is readable");
        let Ok(ast) = Ast::read(source) else {
            panic!("refused: {}", file.path);
        };
        let semantic = Semantic::new(&ast, Annotations::Deferred);
        FileFacts::new(file, roots.module_of(&file.path), &ast, &semantic)
    }

    fn index() -> ProjectIndex {
        let folder: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("resources")
            .join("import_graph");
        let config = Config::load(&folder).expect("the config is valid");
        let files = discover(&folder, &config).expect("the folder is readable");
        let roots = ModuleRoots::new(&folder, &config);
        let facts = files.iter().map(|file| facts(&folder, file, &roots));
        ProjectIndex::new(facts.collect())
    }

    fn id(graph: &ImportGraph, name: &str) -> ModuleId {
        graph.module(name).expect(name)
    }

    fn arrow(graph: &ImportGraph, edge: &ImportEdge) -> String {
        [edge.importer, edge.imported]
            .map(|id| graph.name(id))
            .join(" -> ")
    }

    fn names<'graph>(graph: &'graph ImportGraph, ids: &[ModuleId]) -> Vec<&'graph str> {
        ids.iter().map(|id| graph.name(*id)).collect()
    }

    fn chain(from: &str, to: &str, ignored: &[&str]) -> Option<Vec<String>> {
        let index = index();
        let graph = index.graph();
        let allowed = |edge: &ImportEdge| !ignored.contains(&arrow(graph, edge).as_str());
        let chain = graph.shortest_chain(&[id(graph, from)], &[id(graph, to)], allowed)?;
        Some(chain.into_iter().map(|edge| arrow(graph, edge)).collect())
    }

    #[test]
    fn every_import_of_a_project_module_is_an_edge() {
        let index = index();
        let graph = index.graph();
        let mut found: Vec<(String, &str, bool)> = graph
            .modules()
            .flat_map(|module| graph.imports(module))
            .map(|edge| {
                let path = index.file(edge.file).path.as_str();
                (arrow(graph, edge), path, edge.at_module_level)
            })
            .collect();
        found.sort_unstable();
        let expected = [
            ("run -> shop", "tools/run.py", true),
            ("shop -> shop.cart", "src/shop/__init__.py", true),
            (
                "shop.cart -> shop.cart.price",
                "src/shop/cart/__init__.py",
                true,
            ),
            (
                "shop.cart -> shop.cart.price",
                "src/shop/cart/__init__.py",
                true,
            ),
            (
                "shop.cart.price -> shop.mail",
                "src/shop/cart/price.py",
                false,
            ),
            (
                "shop.cart.price -> shop.stock.level",
                "src/shop/cart/price.py",
                true,
            ),
            ("shop.mail -> shop.stock", "src/shop/mail.pyi", true),
            (
                "shop.stock.level -> shop.stock",
                "src/shop/stock/level.py",
                true,
            ),
            (
                "shop.stock.level -> shop.stock.store",
                "src/shop/stock/level.py",
                true,
            ),
            (
                "shop.stock.store -> shop.mail",
                "src/shop/stock/store.py",
                true,
            ),
            (
                "shop.stock.store -> shop.stock.level",
                "src/shop/stock/store.py",
                true,
            ),
            ("test_cart -> shop.cart", "tests/test_cart.py", true),
            ("test_cart -> shop.cart.price", "tests/test_cart.py", true),
        ];
        let expected = expected.map(|(edge, path, level)| (edge.to_owned(), path, level));
        assert_eq!(found, expected);
    }

    #[test]
    fn a_module_knows_who_imports_it() {
        let index = index();
        let graph = index.graph();
        let mut importers: Vec<&str> = graph
            .importers(id(graph, "shop.mail"))
            .map(|edge| index.file(edge.file).path.as_str())
            .collect();
        importers.sort_unstable();
        assert_eq!(
            importers,
            ["src/shop/cart/price.py", "src/shop/stock/store.py"]
        );
        assert!(graph.module("json").is_none());
        assert!(graph.module("shop.stock.missing").is_none());
    }

    #[test]
    fn the_closure_follows_every_edge_and_ends_on_a_cycle() {
        let index = index();
        let graph = index.graph();
        let closure = |name| {
            let mut found = names(graph, &graph.closure(id(graph, name)));
            found.sort_unstable();
            found
        };
        assert_eq!(
            closure("shop"),
            [
                "shop.cart",
                "shop.cart.price",
                "shop.mail",
                "shop.stock",
                "shop.stock.level",
                "shop.stock.store",
            ]
        );
        assert_eq!(
            closure("shop.stock.level"),
            [
                "shop.mail",
                "shop.stock",
                "shop.stock.level",
                "shop.stock.store",
            ]
        );
        assert!(closure("shop.stock").is_empty());
    }

    #[test]
    fn the_shortest_chain_avoids_what_it_may_not_use() {
        let steps = |steps: &[&str]| Some(steps.iter().map(|step| (*step).to_owned()).collect());
        assert_eq!(
            chain("shop", "shop.stock.store", &[]),
            steps(&[
                "shop -> shop.cart",
                "shop.cart -> shop.cart.price",
                "shop.cart.price -> shop.stock.level",
                "shop.stock.level -> shop.stock.store",
            ])
        );
        assert_eq!(
            chain("shop.cart.price", "shop.stock", &[]),
            steps(&[
                "shop.cart.price -> shop.stock.level",
                "shop.stock.level -> shop.stock",
            ])
        );
        assert_eq!(
            chain(
                "shop.cart.price",
                "shop.stock",
                &["shop.stock.level -> shop.stock"]
            ),
            steps(&["shop.cart.price -> shop.mail", "shop.mail -> shop.stock"])
        );
        let ignored = ["shop.cart.price -> shop.stock.level"];
        assert_eq!(chain("shop", "shop.stock.store", &ignored), None);
        assert_eq!(chain("shop.stock", "shop", &[]), None);
        assert_eq!(
            chain("shop.stock.level", "shop.stock.level", &[]),
            steps(&[
                "shop.stock.level -> shop.stock.store",
                "shop.stock.store -> shop.stock.level",
            ])
        );
    }
}
