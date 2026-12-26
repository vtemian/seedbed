#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use seedbed_python_ast::Ast;
    use seedbed_python_semantic::{
        BindingId, Dialect, Reference, ReferenceKind, Resolution, ScopeKind, Semantic,
    };

    struct File {
        ast: Ast,
        semantic: Semantic,
    }

    fn read_with(source: &str, dialect: Dialect) -> File {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, dialect);
        File { ast, semantic }
    }

    fn read(source: &str) -> File {
        read_with(source, Dialect::module(14))
    }

    fn last<'file>(file: &'file File, name: &str) -> &'file Reference {
        let named = file
            .semantic
            .references()
            .map(|(_, reference)| reference)
            .filter(|reference| file.semantic.name(reference.name) == name);
        named
            .last()
            .unwrap_or_else(|| panic!("no reference {name}"))
    }

    fn resolved(source: &str, name: &str) -> String {
        let file = read(source);
        describe(&file, last(&file, name).resolution)
    }

    fn describe(file: &File, resolution: Resolution) -> String {
        match resolution {
            Resolution::Symbol(id) => {
                let scope = file.semantic.symbol(id).scope;
                format!("{:?}", file.semantic.scope(scope).kind)
            }
            Resolution::ClassCell(_) => "cell".to_owned(),
            Resolution::ClassAttribute => "class attribute".to_owned(),
            Resolution::ModuleAttribute => "module attribute".to_owned(),
            Resolution::Builtin => "builtin".to_owned(),
            Resolution::BuiltinOrStar => "builtin or star".to_owned(),
            Resolution::StarImport => "star".to_owned(),
            Resolution::Unresolved => "unresolved".to_owned(),
        }
    }

    fn lines(file: &File, bindings: &[BindingId]) -> Vec<usize> {
        let source = file.ast.source();
        bindings
            .iter()
            .map(|id| {
                let start = file.semantic.binding(*id).range.start;
                source
                    .bytes()
                    .take(start)
                    .filter(|byte| *byte == b'\n')
                    .count()
                    + 1
            })
            .collect()
    }

    fn reaching(source: &str) -> (Vec<usize>, bool) {
        let file = read(source);
        let found = file.semantic.reaching(last(&file, "x"));
        (lines(&file, &found.bindings), found.may_be_unbound)
    }

    #[test]
    fn names_resolve_in_the_order_of_python() {
        let cases = [
            ("x = 1\ndef f(x): x\n", "x", "Function"),
            ("x = 1\ndef f(): x\n", "x", "Module"),
            ("x = 1\ndef f():\n  x = 2\n  def g(): x\n", "x", "Function"),
            ("def f(): x\nx = 1\n", "x", "Module"),
            ("def f(): x; x = 1\n", "x", "Function"),
            ("x = 1\ndef f():\n  global x\n  def g(): x\n", "x", "Module"),
            ("def f():\n  global x\n  x = 1\ndef g(): x\n", "x", "Module"),
            (
                "def f():\n  x = 1\n  def g():\n    nonlocal x\n    def h(): x\n",
                "x",
                "Function",
            ),
            ("print\n", "print", "builtin"),
            ("x\n", "x", "unresolved"),
            ("from m import *\nx\n", "x", "star"),
            ("from m import *\nprint\n", "print", "builtin or star"),
            (
                "from m import *\n__name__\n",
                "__name__",
                "module attribute",
            ),
            ("__name__\n", "__name__", "module attribute"),
            ("def f[T](a: T): pass\n", "T", "TypeParameters"),
            ("class C[T]:\n  def m(self): T\n", "T", "TypeParameters"),
            ("[x for x in y]\n", "x", "Comprehension"),
            ("[x for x in x]\n", "x", "Comprehension"),
            ("lambda x: x\n", "x", "Lambda"),
            ("match 1:\n  case x: x\n", "x", "Module"),
        ];
        for (source, name, expected) in cases {
            assert_eq!(resolved(source, name), expected, "{source}");
        }
    }

    #[test]
    fn a_class_scope_is_not_seen_from_inside_its_functions() {
        let cases = [
            ("class C:\n  x = 1\n  def m(self): x\n", "unresolved"),
            ("class C:\n  x = 1\n  y = x\n", "Class"),
            ("class C:\n  x = 1\n  [1 for y in x]\n", "Class"),
            ("class C:\n  x = 1\n  [x for y in 1]\n", "unresolved"),
            (
                "class C:\n  x = 1\n  [1 for y in 1 for z in x]\n",
                "unresolved",
            ),
            ("class C:\n  x = 1\n  lambda: x\n", "unresolved"),
            ("class C:\n  x = 1\n  def m(self, a: x): pass\n", "Class"),
            ("class C:\n  x = 1\n  def m[T: x](self): pass\n", "Class"),
            ("class C:\n  x = 1\n  def m[T](self) -> x: pass\n", "Class"),
            ("class C:\n  x = 1\n  type Y = x\n", "Class"),
            (
                "class C:\n  x = 1\n  type Y = [x for y in 1]\n",
                "unresolved",
            ),
            ("class C:\n  x = 1\n  a: x\n", "Class"),
            ("class C:\n  x = 1\n  def m[x](self, a: x): pass\n", "Class"),
            (
                "class C:\n  x = 1\n  class D[x](x): pass\n",
                "TypeParameters",
            ),
            ("class C:\n  x = 1\n  def m[x](self): x\n", "TypeParameters"),
        ];
        for (source, expected) in cases {
            assert_eq!(resolved(source, "x"), expected, "{source}");
        }
    }

    #[test]
    fn a_class_body_falls_back_to_the_module() {
        assert_eq!(resolved("x = 1\nclass C:\n  x = x\n", "x"), "Module");
        assert_eq!(resolved("class C:\n  int = int\n", "int"), "builtin");
        let function = "x = 1\ndef f():\n  x = 2\n  class C:\n    x = x\n";
        assert_eq!(resolved(function, "x"), "Module");
        let file = read("x = 1\nclass C:\n  if a: x = 2\n  y = x\n");
        let reference = last(&file, "x");
        assert_eq!(describe(&file, reference.resolution), "Class");
        let fallback = file.semantic.symbol(reference.fallback.unwrap());
        assert_eq!(file.semantic.scope(fallback.scope).kind, ScopeKind::Module);
        assert_eq!(fallback.references.len(), 1);
    }

    #[test]
    fn a_class_body_that_binds_one_name_many_times_is_read_quickly() {
        let step = "  if a: x = 1\n  x.y\n";
        let source = format!("x = 0\nclass C:\n{}", step.repeat(20_000));
        let started = Instant::now();
        let file = read(&source);
        assert!(started.elapsed() < Duration::from_secs(20));
        assert!(last(&file, "x").fallback.is_some());
    }

    #[test]
    fn class_names_python_provides() {
        assert_eq!(
            resolved("class C:\n  def m(self): __class__\n", "__class__"),
            "cell"
        );
        assert_eq!(
            resolved(
                "class C:\n  def m(self): return lambda: __class__\n",
                "__class__"
            ),
            "cell"
        );
        assert_eq!(resolved("class C: __class__\n", "__class__"), "unresolved");
        assert_eq!(
            resolved("class C: __qualname__\n", "__qualname__"),
            "class attribute"
        );
        assert_eq!(
            resolved("class C:\n  def m(self): __qualname__\n", "__qualname__"),
            "unresolved"
        );
    }

    #[test]
    fn a_private_name_resolves_with_its_class() {
        assert_eq!(
            resolved("class C:\n  __x = 1\n  y = __x\n", "_C__x"),
            "Class"
        );
        assert_eq!(
            resolved("_C__x = 1\nclass C:\n  def m(self): __x\n", "_C__x"),
            "Module"
        );
    }

    #[test]
    fn every_read_of_a_name_is_a_reference() {
        let file = read("x += 1\ndel x\nx.a = x[0] = 1\n");
        let kinds: Vec<ReferenceKind> = file
            .semantic
            .references()
            .map(|(_, reference)| reference.kind)
            .collect();
        let expected = [
            ReferenceKind::Augmented,
            ReferenceKind::Delete,
            ReferenceKind::Load,
            ReferenceKind::Load,
        ];
        assert_eq!(kinds, expected);
        let module = file.semantic.module_scope();
        let symbol = file.semantic.symbol_named(module, "x").unwrap();
        assert_eq!(file.semantic.symbol(symbol).references.len(), 4);
        assert_eq!(file.semantic.symbol(symbol).bindings.len(), 2);
    }

    #[test]
    fn a_reference_reaches_the_bindings_that_may_hold_its_value() {
        let cases: [(&str, &[usize], bool); 26] = [
            ("x = 1\nx = 2\nx\n", &[2], false),
            ("x\nx = 1\n", &[], true),
            ("x: int\nx\n", &[], true),
            ("x = 1\ndel x\nx\n", &[], true),
            (
                "try:\n  import x\nexcept ImportError:\n  x = None\nx\n",
                &[2, 4],
                false,
            ),
            (
                "x = 0\ntry:\n  x = 1\nexcept E:\n  pass\nx\n",
                &[1, 3],
                false,
            ),
            ("try:\n  x = 1\n  x = 2\nexcept E: x\n", &[2, 3], true),
            ("if a:\n  x = 1\nelse:\n  x = 2\nx\n", &[2, 4], false),
            (
                "x = 0\nif a:\n  x = 1\nelif b:\n  x = 2\nelse:\n  x = 3\nx\n",
                &[3, 5, 7],
                false,
            ),
            ("x = 0\nif a:\n  x = 1\nx\n", &[1, 3], false),
            ("x = 0\nif a:\n  x = 1\nelse: x\n", &[1], false),
            ("if a:\n  x = 1\n  x = 2\nx\n", &[3], true),
            ("while a:\n  x\n  x = 1\n", &[3], true),
            ("while a:\n  x = 1\n  x\n  x = 2\n", &[2], false),
            (
                "while a:\n  x = 1\n  while b:\n    x\n    x = 2\n",
                &[2, 5],
                false,
            ),
            ("for b in a:\n  if b:\n    x = 1\n  else: x\n", &[3], true),
            ("x = 0\nfor x in a: pass\nx\n", &[1, 2], false),
            ("x = 0\na and (x := 1)\nx\n", &[1, 2], false),
            ("(x := 1) and a\nx\n", &[1], false),
            ("x = 0\n[(x := b) for b in a]\nx\n", &[1, 2], false),
            ("x = 0\nx = 1\ndef f(): x\nx = 2\n", &[2, 4], false),
            ("def f(): x\ndef x(): pass\n", &[2], false),
            ("x = 0\ndef f():\n  global x\n  x = 1\nx\n", &[1, 4], false),
            ("try: pass\nexcept E as x: pass\nx\n", &[], true),
            ("try: pass\nexcept E as x: x\n", &[2], false),
            (
                "match a:\n  case 1:\n    x = 1\n  case _:\n    x = 2\nx\n",
                &[3, 5],
                false,
            ),
        ];
        for (source, expected, unbound) in cases {
            assert_eq!(reaching(source), (expected.to_vec(), unbound), "{source}");
        }
    }

    #[test]
    fn a_rebinding_that_control_can_skip_keeps_the_earlier_one() {
        let cases: [(&str, &[usize], bool); 14] = [
            (
                "try:\n  x = 1\n  g()\n  x = 2\nexcept E:\n  pass\nx\n",
                &[2, 4],
                true,
            ),
            (
                "x = 0\ntry:\n  g()\n  x = 1\nexcept* E:\n  pass\nx\n",
                &[1, 4],
                false,
            ),
            (
                "try:\n  try:\n    x = 1\n    g()\n    x = 2\n  finally:\n    pass\nexcept E:\n  pass\nx\n",
                &[3, 5],
                true,
            ),
            (
                "try:\n  x = 0\n  if a:\n    x = 1\n  else:\n    x = 2\nexcept E:\n  pass\nx\n",
                &[2, 4, 6],
                true,
            ),
            ("with s():\n  x = 1\n  g()\n  x = 2\nx\n", &[2, 4], true),
            ("x = 0\nwith s(), f() as x:\n  pass\nx\n", &[1, 2], false),
            (
                "for i in r:\n  x = 1\n  if i: break\n  x = 2\nx\n",
                &[2, 4],
                true,
            ),
            (
                "while a:\n  x = 1\n  if a: continue\n  x = 2\nx\n",
                &[2, 4],
                true,
            ),
            (
                "for i in r:\n  for j in r:\n    pass\n  else:\n    x = 1\n    if i: break\n    x = 2\nx\n",
                &[5, 7],
                true,
            ),
            (
                "while a:\n  if b:\n    x = 1\n    if c: continue\n    x = 2\n  else:\n    x\n",
                &[3, 5],
                true,
            ),
            (
                "x = 0\ntry:\n  del x\n  g()\n  x = 1\nexcept E:\n  pass\nx\n",
                &[1, 5],
                true,
            ),
            (
                "x = 0\nfor i in r:\n  del x\n  if i: break\n  x = 1\nx\n",
                &[1, 5],
                true,
            ),
            ("x = 1\nwhile a:\n  x\n  del x\n", &[1], true),
            ("match a:\n  case x if g(x):\n    x = 2\nx\n", &[2, 3], true),
        ];
        for (source, expected, unbound) in cases {
            assert_eq!(reaching(source), (expected.to_vec(), unbound), "{source}");
        }
    }

    #[test]
    fn a_rebinding_that_has_run_hides_the_earlier_one() {
        let cases: [(&str, &[usize], bool); 3] = [
            (
                "try:\n  x = 1\n  g()\n  x = 2\nexcept E:\n  pass\nelse:\n  x\n",
                &[4],
                false,
            ),
            (
                "x = 0\ntry:\n  x = 1\nexcept E:\n  x = 2\nx\n",
                &[3, 5],
                false,
            ),
            (
                "for i in r:\n  x = 0\n  if i:\n    x = 1\n  else:\n    x = 2\n  x\n  break\n",
                &[4, 6],
                false,
            ),
        ];
        for (source, expected, unbound) in cases {
            assert_eq!(reaching(source), (expected.to_vec(), unbound), "{source}");
        }
    }

    #[test]
    fn an_operand_runs_after_the_operands_before_it() {
        for operator in ["and", "or"] {
            let source =
                format!("def f():\n  if a {operator} (x := g()) {operator} x.y:\n    pass\n");
            assert_eq!(reaching(&source), (vec![2], false), "{source}");
        }
        assert_eq!(
            reaching("def f():\n  a and (b or (x := 1)) and x\n"),
            (vec![2], true)
        );
    }

    #[test]
    fn bindings_in_different_arms_exclude_each_other() {
        let exclusive = |source: &str| {
            let file = read(source);
            let module = file.semantic.module_scope();
            let symbol = file.semantic.symbol_named(module, "x").unwrap();
            let bindings = &file.semantic.symbol(symbol).bindings;
            file.semantic.exclusive(bindings[0], bindings[1])
        };
        assert!(exclusive("if a: x = 1\nelse: x = 2\n"));
        assert!(exclusive("if a: x = 1\nelif b: x = 2\n"));
        assert!(exclusive("try: pass\nexcept A: x = 1\nexcept B: x = 2\n"));
        assert!(!exclusive("try: x = 1\nexcept A: x = 2\n"));
        assert!(!exclusive("if a: x = 1\nx = 2\n"));
        assert!(!exclusive("if a: x = 1\nif a: x = 2\n"));
    }

    #[test]
    fn the_slice_of_a_known_generic_is_a_type_wherever_it_is() {
        let cases: [(&str, &[&str]); 8] = [
            ("list['A']()\nx = dict['B', list['C']]\n", &["A", "B", "C"]),
            (
                "from typing import List as L\nimport collections.abc as c\nL['A']\nc.Callable[['B'], 'C']\n",
                &["A", "B", "C"],
            ),
            (
                "from typing import Annotated, Literal\nAnnotated['A', 'n']\nLiteral['l']\nlist[Literal['m']]\n",
                &["A"],
            ),
            (
                "from typing import TypedDict\nTypedDict[{'f': 'A'}]\n",
                &["A"],
            ),
            ("list['A'] = 1\ndel dict['B']\nlist['C'][0] = 1\n", &[]),
            ("x['A']\nother.list['B']\nlist = x\nlist['C']\n", &[]),
            ("def f(list): list['A']\nprint(list[f('B')])\n", &[]),
            (
                "from typing import TypedDict\nclass C(TypedDict, extra_items='A'): pass\nclass D(x, extra_items='B'): pass\n",
                &["A"],
            ),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn type_form_and_alias_parameters_are_types() {
        let source = "from typing import TypeForm, TypeAliasType\nTypeForm('A')\nTypeAliasType('N', int, type_params=('B',))\n";
        assert_eq!(quoted_in(source), ["A", "B"]);
    }

    #[test]
    fn the_keyword_fields_of_a_typed_dict_are_types_before_python_3_13() {
        let source = "from typing import TypedDict\nTypedDict('X', f='A', total='B')\nTypedDict('Y', None, g='C')\nTypedDict('Z', {}, h='D')\n";
        let quoted = |dialect: Dialect| -> Vec<String> {
            let file = read_with(source, dialect);
            let quoted = file.semantic.quoted();
            quoted
                .map(|(_, quoted)| quoted.annotation.ast().source().to_owned())
                .collect()
        };
        assert_eq!(quoted(Dialect::module(12)), ["A", "C"]);
        assert_eq!(quoted(Dialect::stub(12)), ["A", "C"]);
        assert!(quoted(Dialect::module(13)).is_empty());
        assert!(quoted(Dialect::module(14)).is_empty());
    }

    #[test]
    fn a_quoted_annotation_is_found_by_its_id() {
        let file = read("x: \"'int'\"\n");
        let nested: Vec<bool> = file
            .semantic
            .quoted()
            .map(|(id, _)| file.semantic.quoted_annotation(id).place.quoted.is_some())
            .collect();
        assert_eq!(nested, [false, true]);
    }

    #[test]
    fn names_in_a_quoted_annotation_are_references() {
        let source =
            "x: 'list[Foo]' = 1\ndef f(a: \"dict[str, 'Foo']\") -> 'Foo': pass\nclass Foo: pass\n";
        for dialect in [Dialect::module(14), Dialect::module(10)] {
            let file = read_with(source, dialect);
            let found: Vec<(&str, String, bool)> = file
                .semantic
                .references()
                .map(|(_, reference)| {
                    let text = file.ast.text(reference.range);
                    assert_eq!(text, file.semantic.name(reference.name));
                    let resolution = describe(&file, reference.resolution);
                    (text, resolution, reference.place.quoted.is_some())
                })
                .collect();
            let mut foos = found.iter().filter(|found| found.0 == "Foo");
            assert!(foos.all(|found| found.1 == "Module" && found.2));
            assert_eq!(found.iter().filter(|found| found.0 == "Foo").count(), 3);
            assert_eq!(file.semantic.quoted().count(), 4);
            let foo = last(&file, "Foo");
            let reached = file.semantic.reaching(foo);
            assert_eq!(lines(&file, &reached.bindings), [3]);
        }
    }

    #[test]
    fn only_strings_that_stand_for_a_type_are_read_as_annotations() {
        let source = "from typing import Literal as L, Annotated\nimport typing as t\na: L['A']\nb: t.Literal['B']\nc: Annotated['C', 'D']\nd: g('E')\ne = 'F'\nf: f'{1}G'\ntype H[T: 'I'] = 'J'\n";
        let file = read(source);
        let quoted: Vec<&str> = file
            .semantic
            .quoted()
            .map(|(_, quoted)| quoted.annotation.ast().source())
            .collect();
        assert_eq!(quoted, ["C", "I", "J"]);
    }

    fn quoted_in(source: &str) -> Vec<String> {
        let file = read(source);
        let quoted = file.semantic.quoted();
        quoted
            .map(|(_, quoted)| quoted.annotation.ast().source().to_owned())
            .collect()
    }

    #[test]
    fn the_types_of_a_functional_class_and_an_annotated_alias_are_quoted() {
        let cases: [(&str, &[&str]); 6] = [
            (
                "from typing import NamedTuple\nNamedTuple('X', [('f', 'A'), ('g', int)], h='B', **{'i': 'C'})\n",
                &["A", "B", "C"],
            ),
            (
                "from typing import TypedDict\nTypedDict('X', {'f': 'A'}, total='B', extra_items='C', **{'g': 'D'})\n",
                &["A", "C", "g", "D"],
            ),
            (
                "from mypy_extensions import Arg, VarArg\nArg('A', 'n')\nArg(type='B', name='n')\nVarArg('C')\n",
                &["A", "B", "C"],
            ),
            (
                "from typing import TypeAlias\nx: TypeAlias = 'A'\ny: int = 'B'\n",
                &["A"],
            ),
            (
                "import typing\ntyping.NamedTuple(typename='X', fields=[('f', 'A')])\n",
                &["X", "f", "A"],
            ),
            (
                "from other import NamedTuple\nNamedTuple('X', [('f', 'A')])\n",
                &[],
            ),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn a_string_given_to_a_typing_call_as_a_type_is_quoted() {
        let cases: [(&str, &[&str]); 24] = [
            ("from .typing import cast\ncast('A', x)\n", &[]),
            ("from typing import cast\ncast('A', 'B')\n", &["A"]),
            (
                "from typing import cast as c\nc(typ='A', val='B')\n",
                &["A"],
            ),
            ("import typing\ntyping.cast(list['A'], x['B'])\n", &["A"]),
            ("import typing_extensions as t\nt.cast('A', x)\n", &["A"]),
            ("from typing import *\ncast('A', x)\n", &[]),
            (
                "from typing import TypeVar\nTypeVar('T', 'A', 'B')\n",
                &["A", "B"],
            ),
            (
                "from typing import TypeVar\nTypeVar('T', bound='A', default='B', name='C')\n",
                &["A", "B"],
            ),
            (
                "from typing import ParamSpec\nParamSpec('P', bound='A', default=['B'])\n",
                &[],
            ),
            (
                "from typing import TypeVarTuple\nTypeVarTuple('Ts', default='A')\n",
                &[],
            ),
            (
                "from typing import NewType\nNewType('N', 'A')\nNewType(name='N', tp='B')\n",
                &["A", "B"],
            ),
            (
                "from typing import TypeAliasType as T\nT('N', 'A', type_params=('B',))\nT('N', value='C')\n",
                &["A", "B", "C"],
            ),
            (
                "from typing import ForwardRef\nForwardRef('A', module='B')\nForwardRef(arg='C')\n",
                &[],
            ),
            (
                "from annotationlib import ForwardRef\nForwardRef('A')\n",
                &[],
            ),
            (
                "from _typeshed import cast, TypeAlias\ncast('A', x)\ny: TypeAlias = 'B'\n",
                &["A", "B"],
            ),
            (
                "from typing import TypeVar, NewType\nTypeVar('T', *r, 'A')\nNewType(*r, 'B')\n",
                &["A", "B"],
            ),
            (
                "from typing import cast, Literal, Annotated\ncast(Literal['A'], x)\ncast(Annotated['B', 'C'], x)\ncast(\"Literal['D']\", x)\n",
                &["B", "Literal['D']"],
            ),
            ("from sqlalchemy import cast\ncast('A', x)\n", &[]),
            (
                "from typing import cast\nfrom sqlalchemy import cast\ncast('A', x)\n",
                &[],
            ),
            ("def cast(a): pass\ncast('A')\n", &[]),
            ("import typing\nother.cast('A', x)\n", &[]),
            ("from typing import cast\ncast(*a, 'A')\n", &[]),
            ("from typing import cast\ncast(f('A'), x)\n", &[]),
            ("from typing import cast\ncast('not a type', x)\n", &[]),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn a_typing_call_is_known_by_the_scope_it_is_in() {
        let cases: [(&str, &[&str]); 14] = [
            (
                "from typing import cast\ndef f():\n  from sqlalchemy import cast\n  cast('A', x)\ncast('B', x)\n",
                &["B"],
            ),
            (
                "from typing import cast\ndef f():\n  from sqlalchemy import cast\n  def g(): cast('A', x)\ndef h(): cast('B', x)\n",
                &["B"],
            ),
            (
                "def f():\n  from typing import cast\n  cast('A', x)\n  return lambda: cast('B', x)\ncast('C', x)\n",
                &["A", "B"],
            ),
            (
                "from sqlalchemy import cast\ndef f():\n  from typing import cast\n  cast('A', x)\ndef g(): cast('B', x)\n",
                &["A"],
            ),
            (
                "from typing import cast\ndef f(cast): cast('A', x)\n[cast('B', x) for cast in y]\ncast('C', x)\n",
                &["C"],
            ),
            (
                "from typing import cast\nclass C:\n  from sqlalchemy import cast\n  cast('A', x)\n  def m(self): cast('B', x)\n",
                &["B"],
            ),
            (
                "class C:\n  from typing import cast\n  cast('A', x)\n  def m(self): cast('B', x)\n",
                &["A"],
            ),
            (
                "import typing as t\ndef f():\n  import tables as t\n  t.cast('A', x)\ndef g(t): t.cast('B', x)\nt.cast('C', x)\n",
                &["C"],
            ),
            (
                "if x:\n  from typing import cast\nelse:\n  def cast(a, b): return b\ncast('A', x)\n",
                &[],
            ),
            (
                "try:\n  from typing import TypeVar\nexcept ImportError:\n  TypeVar = None\nTypeVar('T', bound='A')\n",
                &[],
            ),
            (
                "def f():\n  global cast\n  from typing import cast\ndef g(): cast('A', x)\n",
                &["A"],
            ),
            (
                "from typing import cast\ndef f():\n  global cast\n  cast('A', x)\n",
                &["A"],
            ),
            (
                "from typing import *\ndef f(cast): cast('A', x)\ndef g(): cast('B', x)\n",
                &[],
            ),
            ("import typing.io\ntyping.cast('A', x)\n", &["A"]),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn a_text_that_a_typing_call_may_take_as_a_type_is_a_forward_text() {
        let cases: [(&str, &[&str]); 10] = [
            ("class C(Base['A']): pass\n", &["A"]),
            (
                "class C(m.Base[int, \"dict['A', f('no')]\"]): pass\n",
                &["A", "dict['A', f('no')]"],
            ),
            ("class C(make('no'), key=x['no']): pass\n", &[]),
            (
                "from typing import ForwardRef\nForwardRef('A', owner='no')\n",
                &["A"],
            ),
            (
                "import annotationlib\nannotationlib.ForwardRef(\"list['A']\")\n",
                &["A", "list['A']"],
            ),
            (
                "from typing import ParamSpec\nParamSpec('no', bound='A', default=['B'])\n",
                &["A", "B"],
            ),
            (
                "from typing import *\nTypeVarTuple('no', default='A')\n",
                &["A"],
            ),
            (
                "if a: from typing import cast\nelse: from other import cast\ncast('A', 'no')\n",
                &["A"],
            ),
            ("from other import ForwardRef\nForwardRef('no')\n", &[]),
            ("from typing import ForwardRef\nForwardRef(f('no'))\n", &[]),
        ];
        for (source, expected) in cases {
            let file = read(source);
            let found = file.semantic.forward_texts(&file.ast);
            let mut found: Vec<&str> = found.iter().map(|text| text.ast().source()).collect();
            found.sort_unstable();
            assert_eq!(found, expected, "{source}");
        }
    }

    #[test]
    fn a_typing_name_is_what_it_was_last_bound_to() {
        let cases: [(&str, &[&str]); 8] = [
            (
                "from typing import cast\ndef f(): cast('A', x)\ncast('B', x)\ndef cast(a, b): pass\ncast('C', x)\n",
                &["B"],
            ),
            (
                "from typing import Optional\ndef f(): Optional['A']\nOptional['B']\nOptional = dict()\n",
                &["B"],
            ),
            (
                "if a:\n  from other import List\nelse:\n  from typing import List\nList['A']\n",
                &["A"],
            ),
            ("if a: list = 1\nlist['A']\ndict['B']\n", &["B"]),
            (
                "from typing import List\ndef f(): List['A']\ndel List\n",
                &[],
            ),
            (
                "from typing import List\nif a: del List\nList['A']\n",
                &["A"],
            ),
            (
                "from typing import cast\ntry: pass\nexcept E as cast: cast('A', x)\ncast('B', x)\n",
                &["B"],
            ),
            ("from other import *\nlist['A']\nList['B']\n", &["A"]),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn a_typing_call_inside_a_quoted_type_takes_types() {
        let cases: [(&str, &[&str]); 3] = [
            (
                "from typing import cast\ny: \"cast('A', 'B')\"\n",
                &["cast('A', 'B')", "A"],
            ),
            (
                "from typing import cast\ncast(\"cast('A', 'B')\", x)\n",
                &["cast('A', 'B')", "A"],
            ),
            (
                "from typing import cast, List\ncast(\"f(cast('List[A]', 1), 'n')\", x)\n",
                &["f(cast('List[A]', 1), 'n')", "List[A]"],
            ),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn a_text_found_to_be_a_type_is_read_like_a_quoted_annotation() {
        let cases: [(&str, &[&str]); 5] = [
            (
                "from other import Literal\nfrom typing import cast\ncast(\"Literal['A']\", x)\n",
                &["Literal['A']", "A"],
            ),
            (
                "from typing import cast\ncast(\"f(list['A'])\", x)\n",
                &["f(list['A'])", "A"],
            ),
            (
                "from other import Annotated\nfrom typing import cast\ncast(\"Annotated[int, list['A']]\", x)\n",
                &["Annotated[int, list['A']]", "A"],
            ),
            (
                "from typing import cast\ndef f():\n  from typing import List\n  cast(\"f(List['A'])\", x)\ncast(\"f(List['B'])\", x)\n",
                &["f(List['B'])", "f(List['A'])", "A"],
            ),
            (
                "import typing as t\nt.cast(\"t.Literal['A', list['B']]\", x)\n",
                &["t.Literal['A', list['B']]"],
            ),
        ];
        for (source, expected) in cases {
            let mut found = quoted_in(source);
            let mut expected = expected.to_vec();
            found.sort_unstable();
            expected.sort_unstable();
            assert_eq!(found, expected, "{source}");
        }
    }

    #[test]
    fn no_text_inside_a_literal_is_a_type() {
        let source = "from typing import List, Literal, cast\nx: Literal[List['A'], cast('B', 1)]\nLiteral[list['C']]\ny: \"Literal[list['D']]\"\n";
        assert_eq!(quoted_in(source), ["Literal[list['D']]"]);
        assert_eq!(quoted_in("x: Literal['A']\n"), ["A"]);
        assert_eq!(quoted_in("from typing import *\nx: Literal['A']\n"), ["A"]);
    }

    #[test]
    fn the_extra_items_of_a_class_that_ends_in_a_typed_dict_are_a_type() {
        let bases = [
            ("class B(TypedDict): pass", "B", true),
            ("class A(TypedDict): pass\nclass B(A): pass", "B[int]", true),
            ("B = TypedDict('n', {})", "B", true),
            ("B: type = TypedDict('n', {})", "B", true),
            ("class B:\n  class C(TypedDict): pass", "B.C", true),
            ("pass", "TypedDict[int]", true),
            ("class B(dict): pass", "B", false),
            ("class A(TypedDict): pass\nB = A", "B", false),
            ("class B(TypedDict): pass\nB = dict", "B", false),
            ("pass", "K", false),
        ];
        for (before, base, is_type) in bases {
            let source = format!(
                "from typing import TypedDict\n{before}\nclass K({base}, extra_items='E'): pass\n"
            );
            let is_read = quoted_in(&source).contains(&"E".to_owned());
            assert_eq!(is_read, is_type, "{source}");
        }
    }

    #[test]
    fn a_string_in_the_arguments_of_a_known_generic_base_is_quoted() {
        let cases: [(&str, &[&str]); 6] = [
            ("class C(list['A']): pass\n", &["A"]),
            ("class C(m.Base['B', list['A']]): pass\n", &["A"]),
            ("class C[T](set['T']): pass\n", &["T"]),
            (
                "from typing import Literal\nclass C(Base[Literal['A']]): pass\n",
                &[],
            ),
            ("class C('A'): pass\n", &[]),
            ("class C(make('A'), key='B', other=x['C']): pass\n", &[]),
        ];
        for (source, expected) in cases {
            assert_eq!(quoted_in(source), expected, "{source}");
        }
    }

    #[test]
    fn a_name_quoted_in_a_typing_call_resolves_like_any_other() {
        let source = "from typing import cast\ndef f(x):\n  return cast('Foo', x)\nclass Foo: pass\nclass Bar[T](list['T']): pass\n";
        let file = read(source);
        let foo = last(&file, "Foo");
        assert_eq!(describe(&file, foo.resolution), "Module");
        assert_eq!(file.ast.text(foo.range), "Foo");
        assert_eq!(lines(&file, &file.semantic.reaching(foo).bindings), [4]);
        let parameter = last(&file, "T");
        assert_eq!(describe(&file, parameter.resolution), "TypeParameters");
    }
}
