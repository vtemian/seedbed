#[cfg(test)]
mod tests {
    use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
    use seedbed_python_ast::{Ast, NodeType};
    use seedbed_python_semantic::{Dialect, Place, QualifiedName, Root, Semantic};

    fn read(source: &str) -> (Ast, Semantic) {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        (ast, semantic)
    }

    fn last_value(ast: &Ast) -> NodeId {
        let values = ast.nodes().filter_map(|id| {
            if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(id) {
                return Some(*value);
            }
            None
        });
        values.last().unwrap()
    }

    fn show(name: &QualifiedName) -> String {
        match name.root {
            Root::Absolute => name.path.clone(),
            Root::Relative(level) => format!("{level}:{}", name.path),
            Root::Local => format!("local:{}", name.path),
        }
    }

    fn one(source: &str) -> Option<String> {
        let (ast, semantic) = read(source);
        let name = semantic.qualified_name(&ast, Place::file(last_value(&ast)));
        name.as_ref().map(show)
    }

    fn all(source: &str) -> Vec<String> {
        let (ast, semantic) = read(source);
        let names = semantic.qualified_names(&ast, Place::file(last_value(&ast)));
        names.iter().map(show).collect()
    }

    #[test]
    fn an_expression_is_named_through_its_import() {
        let cases = [
            ("import subprocess as sp\nsp.run\n", "subprocess.run"),
            ("import subprocess\nsubprocess . run\n", "subprocess.run"),
            ("from typing import cast as c\nc\n", "typing.cast"),
            ("import a.b.c\na.b.c.d\n", "a.b.c.d"),
            ("import a.b.c as x\nx.d\n", "a.b.c.d"),
            ("import os\nimport os.path\nos.path.join\n", "os.path.join"),
            ("from . import a\na.b\n", "1:a.b"),
            ("from ..m.n import a as b\nb.c\n", "2:m.n.a.c"),
            ("print\n", "builtins.print"),
            ("import builtins\nbuiltins.print\n", "builtins.print"),
            ("import sys\ndef f():\n  sys.exit\n", "sys.exit"),
        ];
        for (source, expected) in cases {
            assert_eq!(one(source).as_deref(), Some(expected), "{source}");
        }
    }

    #[test]
    fn a_name_of_this_file_is_local_to_it() {
        let cases = [
            ("def f(): pass\nf\n", "local:f"),
            ("class C:\n  def m(self): pass\nC.m\n", "local:C.m"),
            ("class C:\n  def m(self): pass\n  m\n", "local:C.m"),
            ("def f():\n  def g(): pass\n  g\n", "local:f.<locals>.g"),
            (
                "class C:\n  class D[T]:\n    def m(self):\n      __class__\n",
                "local:C.D",
            ),
            ("x = 1\nx\n", "local:x"),
            ("type X = int\nX\n", "local:X"),
            ("class C:\n  def __m(self): pass\n  __m\n", "local:C.__m"),
            ("def f(): open\ndef open(): pass\nf.a\n", "local:f.a"),
        ];
        for (source, expected) in cases {
            assert_eq!(one(source).as_deref(), Some(expected), "{source}");
        }
    }

    #[test]
    fn a_shadowed_name_never_gives_the_import() {
        for source in [
            "import sp\ndef f(sp):\n  sp.run\n",
            "import sp\ndef f():\n  sp = 1\n  sp.run\n",
            "import sp\nfor sp in a:\n  sp.run\n  [sp.x for sp in a]\n",
            "import sp\ndel sp\nsp.run\n",
            "import sp\nsp().run\n",
            "import sp\nsp[0].run\n",
            "import sp\n(sp.run)()\n",
            "missing.run\n",
            "from m import *\nmissing.run\n",
            "__name__\n",
        ] {
            assert_eq!(one(source), None, "{source}");
        }
        assert_eq!(
            one("import sp\nsp = 1\nsp.run\n").as_deref(),
            Some("local:sp.run")
        );
        assert_eq!(one("print = 1\nprint\n").as_deref(), Some("local:print"));
        assert_eq!(one("print\nprint = 1\n").as_deref(), Some("builtins.print"));
        assert_eq!(
            one("import a as x\nx.b\nimport c as x\n").as_deref(),
            Some("a.b")
        );
    }

    #[test]
    fn an_import_that_control_can_skip_stays_possible() {
        for source in [
            "try:\n  from a import b\n  g()\n  from c import b\nexcept E:\n  pass\nb\n",
            "with s():\n  import a as b\n  g()\n  import c as b\nb\n",
            "for i in r:\n  import a as b\n  if i: break\n  import c as b\nb\n",
        ] {
            assert_eq!(one(source), None, "{source}");
            assert_eq!(all(source).len(), 2, "{source}");
        }
    }

    #[test]
    fn a_star_import_does_not_hide_a_builtin() {
        for source in [
            "from os import *\nopen\n",
            "from os import *\nclass C:\n  open\n",
            "from os import *\ndef f():\n  open\n",
        ] {
            assert_eq!(one(source).as_deref(), Some("builtins.open"), "{source}");
        }
        for source in [
            "from os import *\nif a: open = 1\nopen\n",
            "from os import *\nclass C:\n  if a: open = 1\n  open\n",
            "open\nfrom os import *\nopen = 1\n",
        ] {
            let names = all(source);
            assert!(names.contains(&"builtins.open".to_owned()), "{source}");
        }
        assert_eq!(one("from os import *\nzzz\n"), None);
    }

    #[test]
    fn a_name_with_several_bindings_gives_every_target() {
        let source = "try:\n  from typing import cast\nexcept ImportError:\n  from typing_extensions import cast\ncast\n";
        assert_eq!(one(source), None);
        assert_eq!(all(source), ["typing.cast", "typing_extensions.cast"]);
        let source = "try:\n  import a\nexcept ImportError:\n  a = None\ndef f(a=1): pass\na.b\n";
        assert_eq!(one(source), None);
        assert_eq!(all(source), ["a.b", "local:a.b"]);
        let source = "try: input = raw_input\nexcept NameError: pass\ninput\n";
        assert_eq!(one(source), None);
        assert_eq!(all(source), ["local:input", "builtins.input"]);
        let source = "if a: import x.y\nelse: import x.z\nx.y\n";
        assert_eq!(one(source).as_deref(), Some("x.y"));
        let source = "import os as x\nclass C:\n  if a: import sys as x\n  x.y\n";
        assert_eq!(all(source), ["sys.y", "os.y"]);
        let source = "import os as x\nclass C:\n  if a: x = 1\n  x.y\n";
        assert_eq!(one(source), None);
    }

    #[test]
    fn an_expression_in_a_quoted_annotation_has_a_name_too() {
        let (ast, semantic) = read("import typing as t\nx: 'list[t.Any]'\n");
        let (id, quoted) = semantic.quoted().next().unwrap();
        let inner = quoted.annotation.ast();
        let attribute = inner
            .nodes()
            .find(|id| matches!(inner.kind(*id), NodeKind::Expr(Expr::Attribute { .. })))
            .unwrap();
        let place = Place {
            quoted: Some(id),
            node: attribute,
        };
        let name = semantic.qualified_name(&ast, place).unwrap();
        assert!(name.is("typing.Any"));
        assert_eq!(ast.text(semantic.range(&ast, place)), "t.Any");
    }

    #[test]
    fn a_later_deletion_of_the_module_name_leaves_the_name_of_the_class_certain() {
        let source = "class C:\n  if c:\n    from p import q as x\n  x\ndel x\n";
        assert_eq!(one(source).as_deref(), Some("p.q"));
        assert_eq!(all(source), ["p.q"]);
    }

    #[test]
    fn the_name_of_a_callee_is_the_name_of_its_expression() {
        let source = "import os as o\ndef f(a):\n  a()\n  o.path.join(f(1))\n(lambda: 1)()\n";
        let (ast, semantic) = read(source);
        let calls = ast.of_kind(NodeType::Call);
        let names: Vec<_> = calls
            .map(|call| semantic.callee(&ast, call).map(show))
            .collect();
        let expected = [None, Some("os.path.join"), Some("local:f"), None];
        assert_eq!(names, expected.map(|name| name.map(str::to_owned)));
        assert_eq!(semantic.callee(&ast, ast.tree().root), None);
    }
}
