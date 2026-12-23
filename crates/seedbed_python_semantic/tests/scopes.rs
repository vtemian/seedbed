#[cfg(test)]
mod tests {
    use seedbed_python::{Expr, NodeId, NodeKind};
    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{Annotations, Place, ScopeKind, Semantic};

    fn read(source: &str) -> (Ast, Semantic) {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Annotations::Deferred);
        (ast, semantic)
    }

    fn name(ast: &Ast, text: &str) -> NodeId {
        let found = ast.nodes().find(|id| {
            matches!(ast.kind(*id), NodeKind::Expr(Expr::Name { .. }))
                && ast.text(ast.range(*id)) == text
        });
        found.unwrap_or_else(|| panic!("no name {text}"))
    }

    fn kind(source: &str, text: &str) -> ScopeKind {
        let (ast, semantic) = read(source);
        let scope = semantic
            .scope_of(Place::file(name(&ast, text)))
            .unwrap_or_else(|| panic!("no scope for {text} in {source}"));
        semantic.scope(scope).kind
    }

    fn on_import(source: &str, text: &str) -> bool {
        let (ast, semantic) = read(source);
        semantic.runs_on_import(Place::file(name(&ast, text)))
    }

    #[test]
    fn a_node_belongs_to_the_scope_its_code_runs_in() {
        let class = "class C(base, meta=keyword):\n  here\n  def m(self, p=default): body\n";
        let generic = "class C[T: bound = other](base): pass\n";
        let function = "@decorator\ndef f[T](a: ann = default) -> ret: body\n";
        let cases = [
            (class, "base", ScopeKind::Module),
            (class, "keyword", ScopeKind::Module),
            (class, "here", ScopeKind::Class),
            (class, "default", ScopeKind::Class),
            (class, "body", ScopeKind::Function),
            (generic, "base", ScopeKind::TypeParameters),
            (generic, "bound", ScopeKind::TypeVariable),
            (generic, "other", ScopeKind::TypeVariable),
            (function, "decorator", ScopeKind::Module),
            (function, "default", ScopeKind::Module),
            (function, "ann", ScopeKind::Annotation),
            (function, "ret", ScopeKind::Annotation),
            (function, "body", ScopeKind::Function),
            ("lambda p=default: body\n", "default", ScopeKind::Module),
            ("lambda p=default: body\n", "body", ScopeKind::Lambda),
            ("type X[T] = value\n", "value", ScopeKind::TypeAlias),
            ("x: ann = value\n", "ann", ScopeKind::Annotation),
            ("x: ann = value\n", "value", ScopeKind::Module),
        ];
        for (source, text, expected) in cases {
            assert_eq!(kind(source, text), expected, "{text} in {source}");
        }
    }

    #[test]
    fn only_the_first_iterable_of_a_comprehension_runs_outside_it() {
        let list = "[elt for a in first if test for b in second]\n";
        assert_eq!(kind(list, "first"), ScopeKind::Module);
        assert_eq!(kind(list, "elt"), ScopeKind::Comprehension);
        assert_eq!(kind(list, "test"), ScopeKind::Comprehension);
        assert_eq!(kind(list, "second"), ScopeKind::Comprehension);
        let generator = "(elt for a in first)\n";
        assert_eq!(kind(generator, "first"), ScopeKind::Module);
        assert_eq!(kind(generator, "elt"), ScopeKind::Generator);
        assert_eq!(
            kind("{k: v for k in first}\n", "v"),
            ScopeKind::Comprehension
        );
        assert_eq!(kind("{s for s in first}\n", "s"), ScopeKind::Comprehension);
    }

    #[test]
    fn annotations_run_in_place_when_they_are_not_deferred() {
        let source = "def f(a: ann): pass\n";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused");
        };
        let place = Place::file(name(&ast, "ann"));
        let eager = Semantic::new(&ast, Annotations::Evaluated);
        let scope = eager.scope_of(place).unwrap();
        assert_eq!(eager.scope(scope).kind, ScopeKind::Module);
        assert!(eager.runs_on_import(place));

        let source = "'doc'\nfrom __future__ import annotations\ndef f(a: ann): pass\n";
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused");
        };
        let place = Place::file(name(&ast, "ann"));
        let future = Semantic::new(&ast, Annotations::Evaluated);
        let scope = future.scope_of(place).unwrap();
        assert_eq!(future.scope(scope).kind, ScopeKind::Annotation);
        assert!(!future.runs_on_import(place));
    }

    #[test]
    fn code_that_runs_while_the_module_is_imported() {
        let method = "class C:\n  here\n  @decorator\n  def m(self, p=default): body\n";
        assert!(on_import("here\n", "here"));
        assert!(on_import(method, "here"));
        assert!(on_import(method, "decorator"));
        assert!(on_import(method, "default"));
        assert!(!on_import(method, "body"));
        assert!(on_import("lambda p=default: body\n", "default"));
        assert!(!on_import("lambda p=default: body\n", "body"));
        assert!(on_import("[elt for a in first]\n", "elt"));
        assert!(on_import("tuple(elt for a in first)\n", "elt"));
        assert!(!on_import("def f():\n  class C(base): here\n", "here"));
        assert!(!on_import("def f():\n  class C(base): here\n", "base"));
        assert!(!on_import(
            "def f():\n  def g(p=default): pass\n",
            "default"
        ));
        assert!(!on_import("x: ann = 1\n", "ann"));
        assert!(!on_import("type X = value\n", "value"));
        assert!(on_import("class C[T](base): here\n", "base"));
        assert!(on_import("class C[T](base): here\n", "here"));
        assert!(!on_import("class C[T: bound]: pass\n", "bound"));
    }

    #[test]
    fn a_scope_knows_its_parent_and_the_node_that_opens_it() {
        let (ast, semantic) = read("class C[T]:\n  def m(self): body\n");
        let mut scope = semantic.scope_of(Place::file(name(&ast, "body")));
        let mut chain = Vec::new();
        while let Some(id) = scope {
            let found = semantic.scope(id);
            chain.push((found.kind, ast.contains(found.place.node)));
            scope = found.parent;
        }
        let expected = [
            ScopeKind::Function,
            ScopeKind::Class,
            ScopeKind::TypeParameters,
            ScopeKind::Module,
        ];
        assert_eq!(chain, expected.map(|kind| (kind, true)));
    }

    #[test]
    fn a_long_sum_needs_no_deep_stack() {
        let source = format!("def f(x): return {}\n", vec!["x"; 50_000].join(" + "));
        let (_, semantic) = read(&source);
        assert_eq!(semantic.references().count(), 50_000);
    }
}
