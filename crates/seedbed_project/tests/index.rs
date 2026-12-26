#[cfg(test)]
mod tests {
    use std::fmt::Write;
    use std::time::{Duration, Instant};

    use seedbed_project::{
        CallSite, Definition, DefinitionKind, FileFacts, FileId, Module, ProjectIndex, Resolved,
        Role, SourceFile, UnreadKind,
    };
    use seedbed_python::NodeId;
    use seedbed_python_ast::{Ast, LineIndex};
    use seedbed_python_semantic::{Dialect, Semantic};

    struct Read {
        index: ProjectIndex,
        asts: Vec<Ast>,
    }

    fn module_of(path: &str) -> Option<Module> {
        let stem = path
            .strip_suffix(".pyi")
            .or_else(|| path.strip_suffix(".py"))?;
        if stem.contains('.') {
            return None;
        }
        let package = stem.strip_suffix("/__init__");
        Some(Module {
            name: package.unwrap_or(stem).replace('/', "."),
            is_package: package.is_some(),
            is_private: false,
            is_in_package: false,
        })
    }

    fn facts(path: &str, source: &str) -> (FileFacts, Ast) {
        let Ok(ast) = Ast::read(source.into()) else {
            panic!("refused: {source}");
        };
        let semantic = Semantic::new(&ast, Dialect::module(14));
        let role = if path.starts_with("test") {
            Role::Test
        } else {
            Role::Production
        };
        let file = SourceFile {
            path: path.to_owned(),
            role,
        };
        let facts = FileFacts::new(&file, module_of(path), &ast, &semantic);
        (facts, ast)
    }

    fn read(files: &[(&str, &str)]) -> Read {
        let mut facts = Vec::new();
        let mut asts = Vec::new();
        for (path, source) in files {
            let (fact, ast) = self::facts(path, source);
            facts.push(fact);
            asts.push(ast);
        }
        Read {
            index: ProjectIndex::new(facts),
            asts,
        }
    }

    impl Read {
        fn line(&self, definition: &Definition) -> usize {
            let ast = &self.asts[definition.file.at()];
            let lines = LineIndex::new(ast.source().as_bytes());
            lines.position(ast.range(definition.node).start).line
        }

        fn calls(&self, name: &str) -> Vec<String> {
            let calls = self.index.calls(name).iter();
            calls.map(|call| self.call(call)).collect()
        }

        fn call(&self, call: &CallSite) -> String {
            let ast = &self.asts[call.file.at()];
            let lines = LineIndex::new(ast.source().as_bytes());
            let line = lines.position(ast.range(call.node).start).line;
            let function = call.function.map(|id| &self.index.definition(id).name);
            let path = &self.index.file(call.file).path;
            let function = function.map_or(String::new(), |name| format!(" {name}"));
            let case = if call.in_case { " case" } else { "" };
            format!("{path}:{line}{function}{case}")
        }

        fn at(&self, file: FileId, node: NodeId) -> String {
            let ast = &self.asts[file.at()];
            let range = ast.range(node);
            let lines = LineIndex::new(ast.source().as_bytes());
            let line = lines.position(range.start).line;
            let path = &self.index.file(file).path;
            format!("{path}:{line} {}", ast.text(range))
        }

        fn values(&self, name: &str) -> Vec<String> {
            let sites = self.index.value_sites(name).iter();
            sites.map(|site| self.at(site.file, site.node)).collect()
        }

        fn variables(&self, name: &str) -> Vec<String> {
            let found = self.index.variables_of(name).iter();
            found.map(|one| self.at(one.file, one.node)).collect()
        }

        fn importers(&self, name: &str) -> Vec<&str> {
            let files = self.index.importers_of(name).into_iter();
            files
                .map(|file| self.index.file(file).path.as_str())
                .collect()
        }

        fn bases(&self, name: &str) -> Vec<Vec<&str>> {
            let definitions = self.index.definitions_of(name);
            let bases = definitions.flat_map(|(_, definition)| &definition.bases);
            bases
                .map(|base| base.names.iter().map(String::as_str).collect())
                .collect()
        }
    }

    type Decorated<'read> = (&'read str, Option<&'read str>, usize);

    fn decorators(definition: &Definition) -> String {
        let decorators = definition.decorators.iter();
        let decorators: Vec<String> = decorators.map(|one| one.names.join("|")).collect();
        decorators.join(",")
    }

    #[test]
    fn a_file_has_its_module_role_stars_and_exports() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .a import *\nfrom json import *\n__all__ = ['f', 'g']\n__all__ += ['h']\n",
            ),
            ("pkg/a.py", "def f(): pass\n"),
            ("tests/a.b.py", "from pkg.a import *\n__all__ = names()\n"),
        ]);
        let index = &read.index;
        let graph = index.graph();
        let shown: Vec<_> = index
            .files()
            .map(|(_, file)| {
                let stars: Vec<&str> = file.stars.iter().map(|id| graph.name(*id)).collect();
                let exports = file.exports.as_ref();
                let exports = exports.map(|found| (found.names.join(" "), found.complete));
                (graph.name(file.module), file.role, stars, exports)
            })
            .collect();
        let expected = [
            (
                "pkg",
                Role::Production,
                vec!["pkg.a"],
                Some(("f g h".to_owned(), true)),
            ),
            ("pkg.a", Role::Production, vec![], None),
            (
                "tests/a.b.py",
                Role::Test,
                vec!["pkg.a"],
                Some((String::new(), false)),
            ),
        ];
        assert_eq!(shown, expected);
    }

    #[test]
    fn a_from_import_takes_what_the_name_denotes() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .a import f as g\nfrom .b import *\n",
            ),
            ("pkg/a.py", "def f(): pass\ndef _p(): pass\n"),
            (
                "pkg/b.py",
                "from .c import *\n__all__ = ['one', 'two']\ndef one(): pass\ndef three(): pass\n",
            ),
            ("pkg/c.py", "def two(): pass\ndef four(): pass\n"),
            (
                "user.py",
                "def main():\n  from pkg import g, two\n  from pkg.a import _p\n  from json import loads\n",
            ),
            ("star.py", "from pkg import *\n"),
        ]);
        let init = "pkg/__init__.py";
        assert_eq!(read.importers("pkg.a.f"), [init, "user.py", "star.py"]);
        assert_eq!(read.importers("pkg.a._p"), ["user.py"]);
        assert_eq!(read.importers("pkg.b.one"), [init, "star.py"]);
        assert_eq!(read.importers("pkg.b.three"), [""; 0]);
        assert_eq!(
            read.importers("pkg.c.two"),
            [init, "pkg/b.py", "user.py", "star.py"]
        );
        assert_eq!(read.importers("pkg.c.four"), ["pkg/b.py"]);
        assert_eq!(read.importers("json.loads"), ["user.py"]);
        assert_eq!(read.importers("pkg.g"), [""; 0]);
        assert_eq!(read.importers("pkg.four"), [""; 0]);
    }

    #[test]
    fn every_definition_has_a_qualified_name_decorators_and_a_size() {
        let source = "import functools as ft
from pkg.a import deco
if x:
  @deco
  def f(): pass
else:
  @ft.lru_cache(None)
  async def f():
    'text'
    a = 1
    def g(): return a
    class C: pass
class D[T]:
  @property
  def m(self): pass
  @m.setter
  def m(self, v): pass
  class E:
    def n(self): pass
  @router.get('/')
  @make()()
  def é(self): pass
";
        let read = read(&[("m.py", source), ("pkg/a.py", "def deco(f): return f\n")]);
        let shown: Vec<String> = read
            .index
            .definitions()
            .filter(|(_, definition)| definition.file.at() == 0)
            .map(|(id, definition)| {
                let kind = match definition.kind {
                    DefinitionKind::Function => "def",
                    DefinitionKind::Class => "class",
                };
                assert_eq!(
                    read.index.definition(id).name,
                    definition.name,
                    "an id leads back to its definition"
                );
                format!(
                    "{} {kind} {} {} {}",
                    read.line(definition),
                    definition.name,
                    definition.statements,
                    decorators(definition)
                )
            })
            .collect();
        let expected = [
            "5 def m.f 1 pkg.a.deco",
            "8 def m.f 3 functools.lru_cache",
            "11 def m.f.<locals>.g 1 ",
            "12 class m.f.<locals>.C 1 ",
            "13 class m.D 4 ",
            "15 def m.D.m 1 builtins.property",
            "17 def m.D.m 1 m.D.m.setter",
            "18 class m.D.E 1 ",
            "19 def m.D.E.n 1 ",
            "22 def m.D.é 1 .get,",
        ];
        assert_eq!(shown, expected);
        assert_eq!(read.index.definitions_of("m.f").count(), 2);
        assert_eq!(read.index.definitions_of("m.g").count(), 0);
    }

    #[test]
    fn a_name_that_is_not_called_is_a_value() {
        let read = read(&[
            ("pkg/__init__.py", "from .a import f\n"),
            (
                "pkg/a.py",
                "def f(): pass\ndef g(): pass\ndef called(): pass\ndef typed(): pass\nclass C:\n  def m(self): pass\n  def n(self): pass\n",
            ),
            (
                "user.py",
                "import pkg\nfrom pkg import a as b, f\nfrom pkg.a import C, called, typed\nrows = [f, pkg.a.g]\ncalled()\nC.m\nx: 'list[typed]'\nrun(key=obj.other.last)\nobj.done()\nobj.set = 1\nclass D(C): pass\nD.n\nimport os\nos.path\n",
            ),
        ]);
        let index = &read.index;
        for name in [
            "pkg.a.f",
            "pkg.a.g",
            "pkg.a.typed",
            "pkg.a.C.m",
            "pkg.a.C",
            "user.D",
            "user.D.n",
            "os.path",
            ".n",
            ".other",
            ".last",
        ] {
            assert!(index.is_value(name), "{name}");
        }
        for name in [
            "pkg.a.called",
            "pkg.f",
            "user.f",
            ".done",
            ".set",
            ".m",
            ".path",
            "user.run",
        ] {
            assert!(!index.is_value(name), "{name}");
        }
    }

    #[test]
    fn a_call_site_names_its_callee_its_function_and_its_case() {
        let read = read(&[
            (
                "pkg/a.py",
                "import time\ndef f(): time.sleep(1)\nclass C:\n  async def m(self, x=f()):\n    return [f() for _ in x]\n  def n(self): self.m()\n",
            ),
            (
                "user.py",
                "from pkg.a import f as g, C\nmatch g():\n  case 1 if g():\n    g()\n    match x:\n      case 2: pass\n    g()\n  case _: pass\nh = lambda: g()\ndef k():\n  class L:\n    y = g()\n  @g()\n  def inner(): pass\nC.m(1)\nC().m()\n",
            ),
        ]);
        assert_eq!(read.calls("time.sleep"), ["pkg/a.py:2 pkg.a.f"]);
        assert_eq!(
            read.calls("pkg.a.f"),
            [
                "pkg/a.py:4",
                "pkg/a.py:5 pkg.a.C.m",
                "user.py:2",
                "user.py:3",
                "user.py:4 case",
                "user.py:7 case",
                "user.py:9",
                "user.py:12 user.k",
                "user.py:13 user.k",
            ]
        );
        assert_eq!(read.calls("pkg.a.C"), ["user.py:16"]);
        assert_eq!(read.calls("pkg.a.C.m"), ["user.py:15"]);
        assert_eq!(read.calls(".m"), ["pkg/a.py:6 pkg.a.C.n", "user.py:16"]);
        assert_eq!(read.calls("user.g"), [""; 0]);
    }

    #[test]
    fn a_class_is_a_kind_of_everything_its_bases_are() {
        let read = read(&[
            ("pkg/__init__.py", "from .base import Base as Root\n"),
            (
                "pkg/base.py",
                "import enum\nfrom .loop import Loop\nclass Base(enum.StrEnum): pass\nclass Back(Loop, Exception): pass\n",
            ),
            (
                "pkg/loop.py",
                "from .base import Back\nclass Loop(Back): pass\n",
            ),
            (
                "user.py",
                "import pkg\nfrom pkg import base\nclass A(pkg.Root): pass\nclass B(A, make(), base.Loop, metaclass=M): pass\nclass G(list[int], pkg.base.Base): pass\nclass Plain: pass\n",
            ),
        ]);
        assert_eq!(read.bases("user.A"), [["pkg.base.Base"]]);
        assert_eq!(
            read.bases("user.B"),
            [vec!["user.A"], vec![], vec!["pkg.loop.Loop"]]
        );
        assert_eq!(read.bases("user.G"), [["builtins.list"], ["pkg.base.Base"]]);
        let index = &read.index;
        for class in ["user.A", "user.B", "user.G", "pkg.base.Base"] {
            assert!(index.is_kind_of(class, "enum.StrEnum"), "{class}");
        }
        assert!(!index.is_kind_of("user.Plain", "enum.StrEnum"));
        assert!(index.is_kind_of("user.B", "builtins.Exception"));
        assert!(index.is_kind_of("pkg.loop.Loop", "pkg.loop.Loop"));
        assert!(!index.is_kind_of("user.Plain", "user.Plain"));
        assert_eq!(
            index.kinds("user.B"),
            [
                "user.A",
                "pkg.loop.Loop",
                "pkg.base.Base",
                "pkg.base.Back",
                "enum.StrEnum",
                "builtins.Exception",
            ]
        );
    }

    #[test]
    fn a_name_read_anywhere_is_used() {
        let read = read(&[(
            "m.py",
            "import a
from b import c as d, e
import f.g as h
i = j.k
del l
m += 1
n.o = 1
def p(q: 'r.s', t=u): pass
getattr(v, 'w')
hasattr(v, 'x', 1)
match y:
  case Z(z=1): pass
'%(aa)s %(bb)d' % locals()
'%(cc)s' % values
'{dd.ee[0].ff!r:>{gg}} {{hh}} {}'.format(**locals())
'{ii}'.format(ii=1)
__all__ = ['jj']
p(kk=1)
",
        )]);
        let used = |name: &&str| read.index.is_name_read(name);
        let names = [
            "c", "f.g", "j", "k", "l", "n", "r", "s", "u", "v", "w", "y", "Z", "z", "aa", "bb",
            "dd", "ee", "ff", "jj", "values", "p",
        ];
        let missed: Vec<&str> = names.into_iter().filter(|name| !used(name)).collect();
        assert_eq!(missed, [""; 0]);
        let names = [
            "a", "b", "d", "e", "h", "i", "m", "o", "q", "t", "x", "cc", "hh", "ii", "kk",
        ];
        let extra: Vec<&str> = names.into_iter().filter(used).collect();
        assert_eq!(extra, [""; 0]);
    }

    #[test]
    fn a_reexport_is_followed_through_stars_cycles_and_submodules() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .mail import mail\nfrom . import post\nfrom .loop import lost\n",
            ),
            ("pkg/mail.py", "def mail(): pass\ndef send(): pass\n"),
            ("pkg/post.py", "def post(): pass\n"),
            ("pkg/loop.py", "from .back import lost\n"),
            (
                "pkg/back.py",
                "from .loop import lost\nfrom .stars import *\n",
            ),
            (
                "pkg/stars.py",
                "from .back import *\ndef star(): pass\ndef _own(): pass\n",
            ),
            (
                "user.py",
                "from pkg import mail, post, lost\nfrom pkg.mail import send\nfrom pkg.back import *\nmail()\npost.post()\nlost()\nsend()\nstar()\n_own()\nlen(x)\nunknown()\n",
            ),
            (
                "either.py",
                "try:\n  from pkg.mail import send\nexcept ImportError:\n  def send(): pass\nsend()\n",
            ),
            ("third.py", "from either import send\nsend()\n"),
            (
                "outside.py",
                "from django.db import *\nCharField()\nlen(x)\n",
            ),
        ]);
        assert_eq!(read.calls("pkg.mail.mail"), ["user.py:4"]);
        assert_eq!(read.calls("pkg.post.post"), ["user.py:5"]);
        assert_eq!(read.calls("pkg.lost"), ["user.py:6"]);
        assert_eq!(
            read.calls("pkg.mail.send"),
            ["user.py:7", "either.py:5", "third.py:2"]
        );
        assert_eq!(read.calls("either.send"), ["either.py:5", "third.py:2"]);
        assert_eq!(read.calls("pkg.stars.star"), ["user.py:8"]);
        assert_eq!(read.calls("pkg.stars._own"), [""; 0]);
        assert_eq!(read.calls("builtins.len"), ["user.py:10", "outside.py:3"]);
        assert_eq!(read.calls("outside.CharField"), [""; 0]);
    }

    #[test]
    fn a_name_that_its_module_does_not_bind_ends_the_search() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .mail import mail\nfrom .c import *\n",
            ),
            ("pkg/mail.py", "from outside import *\n"),
            ("pkg/c.py", "def two(): pass\n"),
            (
                "user.py",
                "import pkg\nfrom pkg import mail\nmail()\npkg.two()\npkg.lost()\npkg.mail.send()\n",
            ),
        ]);
        assert_eq!(read.calls("pkg.mail"), ["user.py:3"]);
        assert_eq!(read.calls("pkg.c.two"), ["user.py:4"]);
        assert_eq!(read.calls("pkg.two"), [""; 0]);
        assert_eq!(read.calls("pkg.lost"), ["user.py:5"]);
        assert_eq!(read.calls("pkg.mail.send"), ["user.py:6"]);
        assert_eq!(read.calls(".send"), ["user.py:6"]);
    }

    #[test]
    fn a_name_that_may_be_something_unknown_is_also_read_by_its_attribute() {
        let read = read(&[
            ("pkg.py", "def run(): pass\n"),
            (
                "user.py",
                "def k(c, d):\n  if d:\n    import pkg as c\n  c.run()\n  return c.run\n",
            ),
        ]);
        assert_eq!(read.calls("pkg.run"), ["user.py:4 user.k"]);
        assert_eq!(read.calls(".run"), ["user.py:4 user.k"]);
        assert!(read.index.is_value("pkg.run"));
        assert!(read.index.is_value(".run"));
        assert!(!read.index.is_value(""));
    }

    #[test]
    fn a_star_import_can_hide_the_submodule_it_reads() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .mail import *\nfrom .post import *\n",
            ),
            ("pkg/mail.py", "def mail(): pass\n"),
            ("pkg/post.py", "from . import post\ndef send(): pass\n"),
            (
                "user.py",
                "from pkg import mail, post\nmail()\npost.send()\npost()\n",
            ),
        ]);
        assert_eq!(read.calls("pkg.mail.mail"), ["user.py:2"]);
        assert_eq!(read.calls("pkg.post.send"), ["user.py:3"]);
        assert_eq!(read.calls("pkg.post"), ["user.py:4"]);
    }

    #[test]
    fn a_tree_fifty_thousand_nodes_deep_is_read_quickly() {
        let calls = " + f()".repeat(50_000);
        let attributes = ".next".repeat(50_000);
        let source = format!("def f(): pass\nx = 0{calls}\ny = f{attributes}.last\n");
        let started = Instant::now();
        let read = read(&[("m.py", &source)]);
        assert!(started.elapsed() < Duration::from_secs(20));
        assert_eq!(read.index.calls("m.f").len(), 50_000);
        assert!(read.index.is_value("m.f.next.next"));
        assert!(read.index.is_value(".last"));
    }

    #[test]
    fn a_stub_beside_a_module_adds_to_it() {
        let read = read(&[
            ("pkg/a.py", "def f(): pass\n"),
            (
                "pkg/a.pyi",
                "def f() -> None: ...\ndef only() -> None: ...\n",
            ),
            ("user.py", "from pkg.a import f, only\nf()\nonly()\n"),
        ]);
        let index = &read.index;
        assert_eq!(index.definitions_of("pkg.a.f").count(), 2);
        assert_eq!(read.calls("pkg.a.f"), ["user.py:2"]);
        assert_eq!(read.calls("pkg.a.only"), ["user.py:3"]);
        assert_eq!(index.graph().modules().count(), 2);
    }

    #[test]
    fn a_decorator_without_a_name_still_decorates() {
        let source = "def outer(wrap):
  @wrap
  def f(): pass
  @table['key']
  class C: pass
  @make()()
  @(lambda f: f)
  def g(): pass
  @wrap.inner(1).other
  @(wrap . inner)(2)
  async def h(): pass
def plain(): pass
";
        let read = read(&[("m.py", source)]);
        let shown: Vec<(&str, Vec<Decorated<'_>>)> = read
            .index
            .definitions()
            .map(|(_, definition)| {
                let decorators = definition.decorators.iter().map(|decorator| {
                    let range = read.asts[0].range(decorator.node);
                    let written = decorator.written.as_deref();
                    (read.asts[0].text(range), written, decorator.names.len())
                });
                (definition.name.as_str(), decorators.collect())
            })
            .collect();
        assert_eq!(
            shown,
            [
                ("m.outer", vec![]),
                ("m.outer.<locals>.f", vec![("wrap", Some("wrap"), 0)]),
                ("m.outer.<locals>.C", vec![("table['key']", None, 0)]),
                (
                    "m.outer.<locals>.g",
                    vec![("make()()", None, 0), ("lambda f: f", None, 0)]
                ),
                (
                    "m.outer.<locals>.h",
                    vec![
                        ("wrap.inner(1).other", None, 1),
                        ("(wrap . inner)(2)", Some("wrap.inner"), 1)
                    ]
                ),
                ("m.plain", vec![]),
            ]
        );
    }

    #[test]
    fn a_builtin_is_found_in_a_module_that_its_package_imports() {
        let read = read(&[
            ("pkg/__init__.py", "from . import user\n"),
            ("pkg/user.py", "from outside import *\nlen(x)\n"),
        ]);
        assert_eq!(read.calls("builtins.len"), ["pkg/user.py:2"]);
        assert_eq!(read.calls("pkg.user.len"), [""; 0]);
    }

    #[test]
    fn a_module_reached_through_other_modules_keeps_its_attributes() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from . import tools as kit\nfrom .kit import late\nfrom .kit.deep import x as kit_x\n",
            ),
            ("pkg/tools.py", "def f(): pass\ndef late(): pass\n"),
            ("space/inner/mod.py", "def g(): pass\n"),
            (
                "hub.py",
                "import pkg\nimport space.inner.mod\nimport json as j\nfrom pkg import kit, late\n",
            ),
            (
                "user.py",
                "import hub\nhub.pkg.kit.f()\nhub.kit.f()\nhub.space.inner.mod.g()\nhub.j.loads()\nhub.late()\nhub.kit.lost()\nhub.pkg.kit_x()\n",
            ),
        ]);
        assert_eq!(read.calls("pkg.tools.f"), ["user.py:2", "user.py:3"]);
        assert_eq!(read.calls("space.inner.mod.g"), ["user.py:4"]);
        assert_eq!(read.calls("json.loads"), ["user.py:5"]);
        assert_eq!(read.calls("pkg.tools.late"), ["user.py:6"]);
        assert_eq!(read.calls("pkg.tools.lost"), ["user.py:7"]);
        assert_eq!(read.calls("pkg.tools.deep.x"), ["user.py:8"]);
    }

    #[test]
    fn an_import_that_grows_as_it_is_followed_ends() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "try:\n  from pkg.x import y as x\nexcept ImportError:\n  from pkg.x import z as x\n",
            ),
            ("user.py", "from pkg import x\nx()\nx.a.b()\n"),
        ]);
        let index = &read.index;
        let importers = ["pkg/__init__.py"];
        assert_eq!(index.graph().modules().count(), 2);
        assert_eq!(read.importers("pkg.x.y"), importers);
        assert_eq!(read.importers("pkg.x.z"), importers);
        assert_eq!(read.importers("pkg.x.y.y"), [""; 0]);
        assert_eq!(read.calls("pkg.x"), ["user.py:2"]);
        assert_eq!(read.calls("pkg.x.a.b"), ["user.py:3"]);
    }

    #[test]
    fn the_order_of_the_files_does_not_change_what_a_name_denotes() {
        let mut files = vec![
            (
                "ring/a.py",
                "try:\n  from .b import f\nexcept ImportError:\n  def f(): pass\n",
            ),
            ("ring/b.py", "from .c import *\nfrom .out import f\n"),
            ("ring/c.py", "from .a import *\nfrom .b import *\n"),
            (
                "ring/out.py",
                "if x:\n  from .c import f\nelse:\n  from json import f\n",
            ),
            (
                "user.py",
                "from ring import a, b, c, out\na.f()\nb.f()\nc.f()\nout.f()\n",
            ),
        ];
        let lines = ["user.py:2", "user.py:3", "user.py:4", "user.py:5"];
        for _ in 0..files.len() {
            files.rotate_left(1);
            let forward = read(&files);
            assert_eq!(forward.calls("ring.a.f"), lines);
            assert_eq!(forward.calls("json.f"), lines);
            assert_eq!(forward.calls("ring.c.f"), [""; 0]);
            assert_eq!(forward.importers("ring.a.f").len(), 4);
        }
    }

    #[test]
    fn only_an_import_that_the_project_cannot_hold_is_external() {
        let read = read(&[
            ("space/inner/mod.py", ""),
            ("pkg/__init__.py", ""),
            (
                "user.py",
                "import space.inner\nfrom space import inner\nimport space.other as o, pkg\nfrom pkg import attribute\nimport pkg.compiled\nfrom django.db import *\nfrom json import loads as l, dumps\nfrom .. import up\n",
            ),
        ]);
        let graph = read.index.graph();
        let external = |name| -> Vec<&str> {
            let module = graph.module(name);
            let imports = module.map_or(&[][..], |module| graph.external_imports(module));
            imports.iter().map(|import| import.name.as_str()).collect()
        };
        let mut found = external("user");
        found.sort_unstable();
        let expected = [
            "django.db",
            "json.dumps",
            "json.loads",
            "pkg.compiled",
            "space.other",
        ];
        assert_eq!(found, expected);
        assert_eq!(external("pkg"), [""; 0]);
    }

    fn merged(files: &[(String, String)]) -> ProjectIndex {
        let facts = files.iter().map(|(path, source)| facts(path, source).0);
        let facts: Vec<FileFacts> = facts.collect();
        let started = Instant::now();
        let index = ProjectIndex::new(facts);
        let spent = started.elapsed();
        assert!(spent < Duration::from_mins(1), "{spent:?}");
        index
    }

    #[test]
    fn a_long_chain_of_star_imports_is_merged_quickly() {
        let mut files = vec![("p/m0.py".to_owned(), "def f0(): pass\n".to_owned())];
        for at in 1..800 {
            let before = at - 1;
            files.push((
                format!("p/m{at}.py"),
                format!("from .m{before} import *\ndef f{at}(): pass\ng{at} = f0()\n"),
            ));
        }
        let index = merged(&files);
        assert_eq!(index.importers_of("p.m0.f0").len(), 799);
        assert_eq!(index.importers_of("p.m798.g798").len(), 1);
        assert_eq!(index.calls("p.m0.f0").len(), 799);
    }

    #[test]
    fn a_long_chain_of_reexports_is_merged_quickly() {
        let mut files = vec![("p/m0.py".to_owned(), "class f: pass\n".to_owned())];
        for at in 1..8000 {
            let before = at - 1;
            files.push((
                format!("p/m{at}.py"),
                format!("from .m{before} import f\nf.a{at}()\n"),
            ));
        }
        let index = merged(&files);
        assert_eq!(index.importers_of("p.m0.f").len(), 7999);
        assert_eq!(index.calls("p.m0.f.a7999").len(), 1);
    }

    #[test]
    fn a_long_ring_of_reexports_is_merged_quickly() {
        let mut files = Vec::new();
        for at in 0..8000 {
            let before = (at + 7999) % 8000;
            files.push((
                format!("p/m{at}.py"),
                format!("from .m{before} import *\nfrom .m{before} import f\n"),
            ));
        }
        files.push(("p/m0.pyi".to_owned(), "def f() -> None: ...\n".to_owned()));
        let index = merged(&files);
        assert_eq!(index.importers_of("p.m0.f").len(), 8000);
    }

    #[test]
    fn a_name_that_doubles_at_each_reexport_is_merged_quickly() {
        let mut files = vec![("p/m0.py".to_owned(), "class x: pass\n".to_owned())];
        for at in 1..60 {
            let from = format!("from p.m{}.x import", at - 1);
            let source = format!("try:\n  {from} y as x\nexcept E:\n  {from} z as x\n");
            files.push((format!("p/m{at}.py"), source));
        }
        let index = merged(&files);
        assert_eq!(index.importers_of("p.m0.x.y").len(), 1);
        assert_eq!(index.importers_of("p.m0.x.y.z").len(), 1);
    }

    #[test]
    fn a_package_that_gathers_stars_is_merged_quickly() {
        let mut files = Vec::new();
        for at in 0..100 {
            let names = (0..50).map(|name| format!("def f{at}_{name}(): pass\n"));
            files.push((format!("c/m{at}.py"), names.collect()));
        }
        let gathered = (0..100).map(|at| format!("from .m{at} import *\n"));
        files.push(("c/__init__.py".to_owned(), gathered.collect()));
        for at in 0..600 {
            let source = "from c import *\nf7_7()\nlen(f8_8)\n".to_owned();
            files.push((format!("user{at}.py"), source));
        }
        let index = merged(&files);
        assert_eq!(index.importers_of("c.m99.f99_49").len(), 601);
        assert_eq!(index.calls("c.m7.f7_7").len(), 600);
        assert_eq!(index.calls("builtins.len").len(), 600);
        assert!(index.is_value("c.m8.f8_8"));
    }

    #[test]
    fn an_attribute_of_a_name_from_an_outside_star_is_read_by_its_attribute() {
        let read = read(&[
            (
                "m.py",
                "from numpy import *\nclass C:\n  def cb(self): pass\n  def meth(self): pass\nkeep(obj.cb)\nobj.meth()\nstr.join(x)\n@obj.deco\ndef f(): pass\nclass D(obj.Base): pass\n",
            ),
            (
                "pkg.py",
                "from numpy import *\ntool = make()\ndef run(): pass\n",
            ),
            (
                "user.py",
                "from pkg import *\ntool.go()\nother.stop()\nrun.now()\n",
            ),
            (
                "shut.py",
                "from numpy import *\n__all__ = ['g']\ndef g(): pass\n",
            ),
            ("reader.py", "from shut import *\nstr.split(x)\n"),
        ]);
        assert!(read.index.is_value(".cb"));
        assert_eq!(read.calls(".meth"), ["m.py:6"]);
        assert_eq!(read.calls("builtins.str.join"), ["m.py:7"]);
        assert_eq!(read.calls(".join"), ["m.py:7"]);
        assert_eq!(read.calls(".go"), ["user.py:2"]);
        assert_eq!(read.calls(".stop"), ["user.py:3"]);
        assert_eq!(read.calls("pkg.run.now"), ["user.py:4"]);
        assert_eq!(read.calls(".now"), ["user.py:4"]);
        assert_eq!(read.calls("builtins.str.split"), ["reader.py:2"]);
        assert_eq!(read.calls(".split"), [""; 0]);
        let decorated = read.index.definitions().find(|(_, one)| one.name == "m.f");
        let names = decorated.map(|(_, one)| decorators(one));
        assert_eq!(names.as_deref(), Some(".deco"));
        assert_eq!(read.bases("m.D"), [[""; 0]]);
    }

    #[test]
    fn a_star_import_passes_on_the_submodules_in_all() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .hidden import *\n__all__ = ['sub', 'run', 'space', 'hidden', 'own', 'lost']\ndef run(): pass\nown = 1\n",
            ),
            ("pkg/sub.py", "def f(): pass\ndef g(): pass\n"),
            ("pkg/own.py", "def f(): pass\n"),
            ("pkg/other.py", "def f(): pass\n"),
            ("pkg/hidden.py", "def hidden(): pass\n"),
            ("pkg/space/deep.py", "def h(): pass\n"),
            (
                "user.py",
                "from pkg import *\nsub.f()\nkeep(sub.g)\nrun()\nspace.deep.h()\nhidden()\nown.f()\nother.f()\n",
            ),
            ("again.py", "from user import *\nsub.f()\n"),
        ]);
        assert_eq!(read.calls("pkg.sub.f"), ["user.py:2", "again.py:2"]);
        assert!(read.index.is_value("pkg.sub.g"));
        assert_eq!(read.calls("pkg.run"), ["user.py:4"]);
        assert_eq!(read.calls("pkg.space.deep.h"), ["user.py:5"]);
        assert_eq!(read.calls("pkg.hidden.hidden"), ["user.py:6"]);
        assert_eq!(read.calls("pkg.hidden"), [""; 0]);
        assert_eq!(read.calls("pkg.own.f"), ["user.py:7"]);
        assert_eq!(read.calls("pkg.other.f"), [""; 0]);
        assert_eq!(read.importers("pkg.sub"), ["user.py", "again.py"]);
    }

    #[test]
    fn modules_that_star_import_one_another_share_their_names() {
        let mut files = vec![
            ("p/__init__.py", "from .a import *\nfrom .b import *\n"),
            (
                "p/a.py",
                "from p import *\ndef f(): pass\ndef both(): pass\ndef _own(): pass\n",
            ),
            (
                "p/b.py",
                "from p import *\nfrom q import *\ndef both(): pass\nf()\nboth()\nquiet()\n_own()\n",
            ),
            (
                "q.py",
                "__all__ = ['quiet']\ndef quiet(): pass\ndef loud(): pass\n",
            ),
            ("user.py", "from p import *\nf()\nboth()\nquiet()\nloud()\n"),
            ("one.py", "from p.a import *\nboth()\n"),
        ];
        for _ in 0..files.len() {
            files.rotate_left(1);
            let read = read(&files);
            let sorted = |mut found: Vec<String>| {
                found.sort_unstable();
                found
            };
            assert_eq!(sorted(read.calls("p.a.f")), ["p/b.py:4", "user.py:2"]);
            assert_eq!(sorted(read.calls("p.a.both")), ["one.py:2", "user.py:3"]);
            assert_eq!(sorted(read.calls("p.b.both")), ["p/b.py:5", "user.py:3"]);
            assert_eq!(sorted(read.calls("q.quiet")), ["p/b.py:6", "user.py:4"]);
            assert_eq!(read.calls("q.loud"), [""; 0]);
            assert_eq!(read.calls("p.a._own"), [""; 0]);
            let mut importers = read.importers("p.a.f");
            importers.sort_unstable();
            let all = ["one.py", "p/__init__.py", "p/a.py", "p/b.py", "user.py"];
            assert_eq!(importers, all);
            let mut importers = read.importers("q.quiet");
            importers.sort_unstable();
            assert_eq!(importers, all);
        }
    }

    #[test]
    fn modules_that_all_star_import_one_another_are_merged_quickly() {
        let mut files = Vec::new();
        for at in 0..200 {
            let stars = (0..200).filter(|other| *other != at);
            let stars = stars.map(|other| format!("from .m{other} import *\n"));
            let names = (0..20).map(|name| format!("def f{at}_{name}(): pass\n"));
            let calls = (0..200).map(|other| format!("f{other}_{}()\n", at % 20));
            files.push((
                format!("p/m{at}.py"),
                stars.chain(names).chain(calls).collect(),
            ));
        }
        let index = merged(&files);
        assert_eq!(index.calls("p.m7.f7_7").len(), 10);
        for (_, definition) in index.definitions() {
            assert_eq!(index.importers_of(&definition.name).len(), 200);
        }
    }

    #[test]
    fn a_value_is_read_at_its_sites_through_reexports() {
        let read = read(&[
            ("pkg/__init__.py", "from .views import show\n"),
            (
                "pkg/views.py",
                "def show(): pass\ndef other(): pass\nx = show\n",
            ),
            (
                "pkg/routes.py",
                "from pkg import show, views\nROUTES = [Route('/', show), Route('/x', views.show)]\nshow()\ny: 'list[show]' = show\nz: \"list['show']\"\n",
            ),
        ]);
        assert_eq!(
            read.values("pkg.views.show"),
            [
                "pkg/views.py:3 show",
                "pkg/routes.py:2 show",
                "pkg/routes.py:2 views.show",
                "pkg/routes.py:4 'list[show]'",
                "pkg/routes.py:4 show",
                "pkg/routes.py:5 \"list['show']\"",
            ]
        );
        assert_eq!(read.values("pkg.views.other"), [""; 0]);
        assert_eq!(read.values("pkg.show"), [""; 0]);
    }

    #[test]
    fn a_configured_name_is_resolved_or_said_to_be_missing() {
        let read = read(&[
            (
                "pkg/__init__.py",
                "from .a import run as go, LIMIT, gone\nfrom .a import *\nfrom time import sleep\n",
            ),
            (
                "pkg/a.py",
                "class C:\n  size = 1\n  def m(self): pass\ndef run(): pass\nif x:\n  LIMIT = 1\nelse:\n  LIMIT: int = 2\nDECLARED: int\nfor item in y: pass\ndef f():\n  global LATE\n  LATE = 3\n  local = 4\n",
            ),
            (
                "either.py",
                "try:\n  from pkg.a import run\nexcept ImportError:\n  def run(): pass\n",
            ),
            ("space/deep.py", ""),
        ]);
        let index = &read.index;
        let found =
            |names: &[&str]| Resolved::Names(names.iter().map(|name| (*name).to_owned()).collect());
        for (name, names) in [
            ("pkg.go", &["pkg.a.run"][..]),
            ("pkg.LIMIT", &["pkg.a.LIMIT"]),
            ("pkg.C.m", &["pkg.a.C.m"]),
            ("pkg.item", &["pkg.a.item"]),
            ("pkg.LATE", &["pkg.a.LATE"]),
            ("pkg.sleep", &["time.sleep"]),
            ("either.run", &["either.run", "pkg.a.run"]),
            ("pkg.a", &["pkg.a"]),
            ("space", &["space"]),
        ] {
            assert_eq!(index.resolve(name), found(names), "{name}");
        }
        for name in [
            "pkg.gone",
            "pkg.lost",
            "pkg.a.C.lost",
            "pkg.a.C.size",
            "pkg.a.DECLARED",
            "pkg.a.local",
            "pkg.a.run.x",
        ] {
            assert_eq!(index.resolve(name), Resolved::Missing, "{name}");
        }
        for name in ["time.sleep", "open", "builtins.open", ".run", ""] {
            assert_eq!(index.resolve(name), Resolved::Outside, "{name}");
        }
        assert_eq!(
            read.variables("pkg.a.LIMIT"),
            ["pkg/a.py:6 LIMIT = 1", "pkg/a.py:8 LIMIT: int = 2"]
        );
        assert_eq!(read.variables("pkg.a.LATE"), ["pkg/a.py:13 LATE = 3"]);
        assert_eq!(read.variables("pkg.LIMIT"), [""; 0]);
        assert_eq!(read.variables("pkg.a.run"), [""; 0]);
    }

    #[test]
    fn the_calls_below_a_prefix_are_found_together() {
        let read = read(&[
            ("net.py", "from requests import get as fetch\n"),
            (
                "user.py",
                "import requests, requests_mock, net\nrequests.post(x)\nnet.fetch(x)\nrequests.sessions.Session()\nrequests_mock.go()\nrequests()\nrequests.post(y)\n",
            ),
        ]);
        let below = |prefix| -> Vec<(&str, usize)> {
            let found = read.index.calls_below(prefix).into_iter();
            found.map(|(name, calls)| (name, calls.len())).collect()
        };
        assert_eq!(
            below("requests"),
            [
                ("requests.get", 1),
                ("requests.post", 2),
                ("requests.sessions.Session", 1),
            ]
        );
        assert_eq!(below("requests.post"), [("", 0); 0]);
    }

    #[test]
    fn one_definition_has_its_own_kinds() {
        let read = read(&[(
            "m.py",
            "import enum\nclass Root(enum.Enum): pass\nif x:\n  class A(Root): pass\nelse:\n  class A(Exception): pass\nclass B(A): pass\n",
        )]);
        let index = &read.index;
        let of = |name| -> Vec<Vec<&str>> {
            let definitions = index.definitions_of(name);
            definitions.map(|(id, _)| index.kinds_of(id)).collect()
        };
        assert_eq!(
            of("m.A"),
            [vec!["m.Root", "enum.Enum"], vec!["builtins.Exception"]]
        );
        let both = ["m.Root", "builtins.Exception", "enum.Enum"];
        assert_eq!(index.kinds("m.A"), both);
        assert_eq!(of("m.B"), [["m.A", both[0], both[1], both[2]]]);
    }

    #[test]
    fn two_modules_of_one_name_make_their_names_ambiguous() {
        let read_as = |path: &str, source: &str| {
            let (_, ast) = facts(path, source);
            let module = Module {
                name: "util".to_owned(),
                is_package: false,
                is_private: false,
                is_in_package: false,
            };
            let file = SourceFile {
                path: path.to_owned(),
                role: Role::Production,
            };
            let semantic = Semantic::new(&ast, Dialect::module(14));
            FileFacts::new(&file, Some(module), &ast, &semantic)
        };
        let index = ProjectIndex::new(vec![
            read_as("p/x/src/util.py", "def f(): pass\ndef g(): pass\nV = 1\n"),
            read_as("p/x/src/util.pyi", "def g() -> None: ...\n"),
            read_as("p/y/src/util.py", "def f(): pass\nV = 2\n"),
        ]);
        let files = index.definitions_of("util.f");
        let files: Vec<&str> = files
            .map(|(_, one)| index.file(one.file).path.as_str())
            .collect();
        assert_eq!(files, ["p/x/src/util.py", "p/y/src/util.py"]);
        assert!(index.is_ambiguous("util.f"));
        assert!(index.is_ambiguous("util.V"));
        assert!(!index.is_ambiguous("util.g"));
        assert!(!index.is_ambiguous("util.lost"));
    }

    fn unread(read: &Read) -> Vec<String> {
        let found = read.index.unread().iter();
        let shown = found.map(|one| {
            let kind = match one.kind {
                UnreadKind::Attribute => "attribute",
                UnreadKind::Class => "class",
                UnreadKind::Function => "function",
                UnreadKind::Import => "import",
                UnreadKind::Method => "method",
                UnreadKind::Property => "property",
                UnreadKind::Variable => "variable",
            };
            let place = read.at(one.file, one.node);
            let place = place.split(' ').next().unwrap_or_default();
            format!("{kind} {} {place}", one.name)
        });
        shown.collect()
    }

    #[test]
    fn a_name_bound_and_read_nowhere_is_unread() {
        let source = "import a.b, c as d
from __future__ import e
from f import *
class g:
  h: int = 1
  def i(self): self.j = 1
  @classmethod
  def k(l): pass
  @property
  def m(n): pass
  def o(self, /): pass
q, _r, __s__ = 1, 2, 3
try: pass
except t as u: pass
match v:
  case w: pass
";
        let read = read(&[("one.py", source), ("two.py", "print(l, x)\ny = 1\n")]);
        let expected = [
            "import a one.py:1",
            "import d one.py:1",
            "class g one.py:4",
            "variable h one.py:5",
            "method i one.py:6",
            "attribute j one.py:6",
            "method k one.py:8",
            "property m one.py:10",
            "variable n one.py:10",
            "function o one.py:11",
            "variable q one.py:12",
            "variable y two.py:2",
        ];
        assert_eq!(unread(&read), expected);
    }

    #[test]
    fn a_name_that_a_test_runner_a_package_or_a_library_reads_is_not_unread() {
        let tested = "def test_a(): pass
def setup_module(): pass
def b(): pass
class TestC:
  def test_d(self): pass
  def setup_method(self): pass
  def e(self): pass
";
        let read = read(&[
            ("pkg/__init__.py", "from f import g\n"),
            ("pkg/m.py", tested),
            ("pkg/tests/m.py", tested),
            ("pkg/test_m.py", "def test_h(): pass\n"),
            ("pkg/m_test.py", "def test_i(): pass\n"),
            ("testing.pyi", "def test_j(): pass\n"),
            (
                "n.py",
                "from logging import handlers\nhandlers.propagate = 1\nclass Filter: pass\n",
            ),
        ]);
        let expected = [
            "function test_a pkg/m.py:1",
            "function setup_module pkg/m.py:2",
            "function b pkg/m.py:3",
            "class TestC pkg/m.py:4",
            "method test_d pkg/m.py:5",
            "method setup_method pkg/m.py:6",
            "method e pkg/m.py:7",
            "function b pkg/tests/m.py:3",
            "method e pkg/tests/m.py:7",
            "class Filter n.py:3",
        ];
        assert_eq!(unread(&read), expected);
    }

    #[test]
    fn a_name_in_a_text_that_a_typing_call_may_take_as_a_type_is_read() {
        let source = "from typing import ForwardRef
class A: pass
class B: pass
ForwardRef('list[A]', owner='B')
";
        let read = read(&[("m.py", source)]);
        assert_eq!(unread(&read), ["class B m.py:3"]);
    }

    #[test]
    fn the_descendants_of_a_class_are_found_through_every_file() {
        let read = read(&[
            (
                "base.py",
                "from pydantic import BaseModel as Base\nclass A(Base): pass\n",
            ),
            ("pkg/__init__.py", "from base import A as B\n"),
            ("loop.py", "from ring import Ring\nclass Loop(Ring): pass\n"),
            ("ring.py", "from loop import Loop\nclass Ring(Loop): pass\n"),
            (
                "user.py",
                "import pkg\nclass C(pkg.B[int]): pass\nclass BaseModel: pass\nclass D(BaseModel): pass\n",
            ),
        ]);
        let named = |roots: &[&str]| {
            let found = read.index.descendants(roots);
            let mut names: Vec<&str> = found
                .into_iter()
                .map(|id| read.index.definition(id).name.as_str())
                .collect();
            names.sort_unstable();
            names
        };
        assert_eq!(named(&["pydantic.BaseModel"]), ["base.A", "user.C"]);
        assert_eq!(named(&["user.BaseModel", "base.A"]), ["user.C", "user.D"]);
        assert_eq!(named(&["loop.Loop"]), ["loop.Loop", "ring.Ring"]);
        assert_eq!(named(&["missing"]), [""; 0]);
    }

    #[test]
    fn a_long_line_of_subclasses_is_followed_quickly() {
        let mut source = "class C0(dict): pass\n".to_owned();
        for at in 1..20_000 {
            writeln!(source, "class C{at}(C{}): pass", at - 1).expect("a string is writable");
        }
        let read = read(&[("m.py", &source)]);
        let started = Instant::now();
        assert_eq!(read.index.descendants(&["builtins.dict"]).len(), 20_000);
        assert!(started.elapsed() < Duration::from_secs(5));
    }
}
