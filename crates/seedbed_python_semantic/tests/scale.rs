#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{Annotations, Semantic};

    const MANY: usize = 12_000;

    fn named(source: &str) -> usize {
        let started = Instant::now();
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Annotations::Evaluated);
        let references = semantic.references();
        let names = references.filter_map(|(_, reference)| {
            assert!(started.elapsed() < Duration::from_secs(30), "too slow");
            semantic.qualified_name(&ast, reference.place)
        });
        names.count()
    }

    #[test]
    fn a_function_defined_many_times_names_itself_in_linear_time() {
        let source = "def f():\n    return f()\n".repeat(MANY);
        assert_eq!(named(&source), MANY);
    }

    #[test]
    fn a_class_defined_many_times_names_itself_in_linear_time() {
        let source = "class A:\n    def make(self):\n        return A()\n".repeat(MANY);
        assert_eq!(named(&source), MANY);
    }

    #[test]
    fn a_name_bound_many_times_on_a_condition_is_read_in_linear_time() {
        let bound = "if a:\n    x = 1\n".repeat(MANY);
        let read = "x\n".repeat(MANY);
        assert_eq!(named(&format!("{bound}{read}")), MANY);
    }

    #[test]
    fn a_name_bound_many_times_in_a_loop_is_read_in_linear_time() {
        let body = "    if a:\n        x = 1\n    x\n".repeat(MANY);
        assert_eq!(named(&format!("while a:\n{body}")), MANY);
    }

    #[test]
    fn a_global_bound_in_many_functions_is_read_in_linear_time() {
        let source = "def g():\n    global x\n    x = 1\n    x\n".repeat(MANY);
        assert_eq!(named(&source), MANY);
    }
}
