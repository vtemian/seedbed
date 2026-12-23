#[cfg(test)]
mod tests {
    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{Annotations, Semantic};

    fn exports(source: &str) -> Option<(Vec<String>, bool)> {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Annotations::Deferred);
        let exports = semantic.exports(&ast)?;
        for export in &exports.names {
            assert!(ast.text(export.range).starts_with(['"', '\'']));
        }
        let names = exports.names.into_iter().map(|export| export.name);
        Some((names.collect(), exports.complete))
    }

    fn check(source: &str, names: &[&str], complete: bool) {
        let names = names.iter().map(|name| (*name).to_owned()).collect();
        assert_eq!(exports(source), Some((names, complete)), "{source}");
    }

    #[test]
    fn a_module_without_all_has_no_exports() {
        assert_eq!(exports("x = 1\n"), None);
        assert_eq!(exports("class C: __all__ = ['a']\n"), None);
    }

    #[test]
    fn literal_forms_are_read() {
        check("__all__ = ['a', 'b' 'c']\n", &["a", "bc"], true);
        check("__all__ = 'a', 'b'\n", &["a", "b"], true);
        check("__all__: list[str] = ['a']\n", &["a"], true);
        check("__all__ = ['a'] + ['b'] + ('c',)\n", &["a", "b", "c"], true);
        check("__all__ = ['a']\n__all__ += ['b']\n", &["a", "b"], true);
        check(
            "__all__ = ['a']\n__all__.extend(['b'])\n",
            &["a", "b"],
            true,
        );
        check("__all__ = ['a']\n__all__.append('b')\n", &["a", "b"], true);
        check(
            "__all__ = ['a']\n__all__ = __all__ + ['b']\n",
            &["a", "b"],
            true,
        );
        check("__all__ = ['a']\n__all__ = ['b']\n", &["b"], true);
        check("__all__ = ['a']\n__all__.sort()\n", &["a"], true);
        check("__all__ = ['a']\n__all__.__len__()\n", &["a"], true);
        check(
            "__all__ = ['a']\nif x: __all__ += ['b']\n",
            &["a", "b"],
            true,
        );
        check(
            "if x: __all__ = ['a']\nelse: __all__ = ['b']\n",
            &["a", "b"],
            true,
        );
        check("__all__ = []\n", &[], true);
        check("__all__ = ['a']\nprint(__all__)\n", &["a"], true);
    }

    #[test]
    fn anything_else_is_not_fully_known() {
        check("__all__ = ['a', b]\n", &["a"], false);
        check("__all__ = ['a', *b]\n", &["a"], false);
        check("__all__ = ['a'] + b.__all__\n", &["a"], false);
        check("__all__ = f()\n", &[], false);
        check("__all__ = [n for n in b]\n", &[], false);
        check("__all__ = ['a']\n__all__ += b.__all__\n", &["a"], false);
        check(
            "__all__ = ['a']\n__all__.extend(b.__all__)\n",
            &["a"],
            false,
        );
        check("__all__ = ['a']\n__all__.append(b)\n", &["a"], false);
        check("__all__ = ['a']\n__all__.remove('a')\n", &["a"], false);
        check("__all__ = ['a']\n__all__[0] = 'b'\n", &["a"], false);
        check(
            "__all__ = ['a']\ndef f(): __all__.append('b')\n",
            &["a"],
            false,
        );
        check(
            "__all__ = ['a']\ndef f():\n  global __all__\n  __all__ = ['b']\n",
            &["a"],
            false,
        );
        check("__all__ = ['a']\n__all__.__iadd__(['b'])\n", &["a"], false);
        check("__all__ = ['a']\n__all__.__imul__(0)\n", &["a"], false);
        check(
            "__all__ = ['a']\n__all__.__setitem__(0, 'b')\n",
            &["a"],
            false,
        );
        check("from m import __all__\n", &[], false);
        check("__all__, x = ['a'], 1\n", &[], false);
        check("__all__ = f()\n__all__ = ['a']\n", &["a"], true);
    }

    #[test]
    fn a_long_concatenation_needs_no_deep_stack() {
        let source = format!("__all__ = {}\n", vec!["['a']"; 20_000].join(" + "));
        assert_eq!(exports(&source).unwrap().0.len(), 20_000);
    }
}
