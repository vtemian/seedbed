# Differences from the references

`make rules-corpus` compares every rule with the script or tool it replaces and fails on a
difference nobody has explained. This file explains the ones that are meant.

An entry is a second-level heading with the name of the rule, then one third-level heading for each
class of difference: a kebab-case name, and below it what the reference does, what the rule does and
why the rule is right, with one line of code that shows it. `tools/rules/expected.py` holds the
predicate that recognises the class, under the same rule and the same name. The tool fails when one
of the two has a name that the other lacks. A bug is fixed, never listed here.

## blank-after-def

### comment-in-the-gap

The reference looks only at the blank lines that touch the first statement, so a comment between
that statement and a blank line hides the blank line, and with blank lines on both sides of the
comment it reports the later one. The rule reports the first blank line between the signature and
the statement, which is what the definition asks: a comment does not join the body to the signature.
`def f():` then an empty line, `# why` and `return 1`.

### decorated-first-statement

The reference counts a decorated first statement from its `def` or `class` line, so the line above
is the decorator and it sees no blank line. The statement starts at its first `@`.
`def f():` then an empty line, `@cache` and `def g():`.

## blank-after-return

### decorated-next-statement

The reference counts the next statement from its `def` or `class` line, so a decorator written
right after a statement that returns looks like a gap. The statement starts at its first `@`.
`return self` then `@property` on the next line.

## block-spacing

### decorated-after-a-block

The reference counts the statement after a block from its `def` or `class` line, so it misses a
decorator written on the line after the block. The statement starts at its first `@`.
`    pass` then `@property` on the next line.

### except-star

The reference's list of blocks has `Try` and not `TryStar`, although `try` with `except*` is a block
like any other.
`count = 0` then `try:` on the next line, with `except* ValueError:`.

### orelse-and-finalbody

The reference reads only the lists named `body`, so it never looks at the statements under `else:`
and `finally:`. The rule checks every statement list.
`finally:` then `close()` and `if done:` on the next line.

## classes

### base-in-another-module

The reference finds the module of an imported base only in sisif's own folders and otherwise looks the
imported name up in its lists. In any other project a subclass of a class from another file has no
kind for it. The rule follows the import through the project index and gives the subclass the kind of
the class it leads to, so it also looks for behavior there. Here and under `name-from-a-star-import`, only a reference finding of no kind and a
finding of behavior by the rule alone belong to the class.
`class StepEvent(Record):` with `from backend.kernel.models import Record`.

### library-that-is-listed

Only the standard library itself has this: the module that defines a listed base also subclasses it. The
reference reads the base as the plain class it finds in the file. The rule matches the qualified name
with its lists first, so the class has the kind it has everywhere else.
`class _StoreAction(Action):` in `argparse.py`.

### name-from-a-star-import

The reference reads star imports only of modules in sisif's own folders, so a decorator or a base
that comes from one has no meaning for it. The rule resolves it. A decorator that gives a second kind
leaves the class without one, where the reference checks it as the kind of its base.
`@dataclass` after `from dataclasses import *`, where `dataclasses` is a module of the project.

### uncalled-not-implemented

The reference takes `raise NotImplementedError()` for a protocol stub but not the same without the
call. The rule takes both.
`def read(self): raise NotImplementedError` in a `Protocol`.

## function-size

### names-of-a-nested-definition

The reference skips a `def` or `class` nested below a statement, but enters one that is itself a
statement of the body and counts its local names for the outer function too. The rule counts the
names of the function's own scope, so a function holds the same number wherever its inner
definition sits. A lone inner function with these names was enough to report the outer one:

```python
def outer():
    def inner(): a = b = c = d = e = f = g = h = i = 0
```

## indirection

The definition asks that the merged function keeps every limit, so the rule measures the two bodies
with the counts the limits are enforced with: those of `function-size`, `cognitive-complexity` and
`nesting`, and ruff's for statements, branches, returns and cyclomatic complexity. The reference has
its own counts and no cyclomatic one.

### complexity-of-the-whole-chain

The reference adds up the cognitive complexity of the entry point and of every helper below it, and
reports nothing when that is above 15. Moving one helper into its caller changes one function, and the
definition asks whether that one keeps the limit.
`add_headers_and_files -> attachment_row -> mime_attachment`, where the last two score 4 together and
the whole chain from its entry point 29.

### names-of-a-nested-definition

The reference counts the local names of a `def` that is a direct statement of the body, as its
`function-size` does. The rule counts the names of the function's own scope.
`def clearance(mesh):` with `def clear(branch):` in it, which binds four names of its own.

### statements-ruff-leaves-out

The reference counts every statement. ruff's `too-many-statements`, which holds the limit of 15, does
not count `return` or `for`.
`return value` at the end of a merged body of 16 statements.

### use-outside-the-import-root

The comparison names modules from one import root, so the reference takes a file outside it for a
module of its own and misses a use in another file. The rule resolves the import, and a helper with
two uses is not a single-use helper.
`check_vocabulary.spelled_words(tree, frozenset())` in a test of `tools/check_vocabulary.py`.

## log-arguments

### wider-reference-names

The reference also treats `reply`, `message`, `exc`, `err`, `exception`, `detail`, `reason`,
`command`, `line` and `data` as external text. The definition names six words: `output`, `text`,
`error`, `body`, `stdout` and `stderr`. A name outside them is raw only when it is assigned from a
raw value.
`logger.info("%s", reason)`

## names

### name-as-written

The reference prints the NFKC form of a name, which is what CPython keeps. The rule compares and
prints the name as it is written.
`µ = 2` is reported as `µ` (U+00B5), not as `μ` (U+03BC).

### parameter-line

The reference reports a parameter on the line of its `def` or `lambda`. The rule reports it on the
line where it is written.
`def compare(` then `    a,` on the next line.

## nested-sequences

### generic-alias-argument

The reference follows an alias only when a type argument is its bare name, so a generic alias given
arguments hides the list it stands for. The rule follows the alias either way: it is still a sequence
type inside a sequence type.
`type Tree[X] = list[X]` then `Tree[Tree[int]]`.

### type-parameter-named-as-an-alias

The reference keeps one table of alias names for the whole file, so a type parameter with the name
of a sequence alias declared elsewhere reads as that sequence. The rule resolves the name in its
scope, where it is the parameter.
`type X = list[int]` in a function, then `type Box[X] = list[X]`.

## no-coercion

### keyword-arguments

The reference reads the positional, star and keyword-only parameters and skips `**kwargs`. The
definition names every parameter, and `**kwargs: Any` leaves the function to work out each value.
`def handle(self, **options: Any):`.

### own-any

The reference takes any name spelled `Any` for `typing.Any`. The rule asks what the name is, and a
class the file defines under that name is its own type. In the standard library this is `typing.py`
itself.
`class Any: ...` then `def f(x: Any):`.

## no-comments

The reference prints the comment alone. The rule says `comment: <text>`, so `REWORDED` in
`tools/rules/expected.py` puts that prefix on the reference's messages before the comparison.

### suppression-comment

The reference reports a suppression comment here and again in `check_noqa.py`. The rule leaves it
to `no-suppressions`, so that one comment is one finding.

`import os  # noqa: F401`

## one-liners

A rule reads a name by its binding. A load of `x.name` whose object is unknown (a parameter, `self`,
a call result) passes every method called `name` by name, as the reference does, and passes no
function outside a class, as the reference does not.

### bare-not-implemented

The reference takes `raise NotImplementedError` for a stub only when the exception is called. The
definition names the statement, called or not.
`def read(self): raise NotImplementedError`.

### bound-another-way

The reference reports a definition whose name is also bound in another way in the same scope, under a
block: a fallback for an optional import, or one definition per branch. No use of the name can be
replaced by the body, so the rule leaves every such definition alone.
`try: from speedups import _fast` then `except ImportError:` and `def _fast(): return None`.

### definition-as-the-statement

The reference does not count `def` and `class` among the compound statements. Python does, and a body
that is one definition is not an expression to write at the call.
`def make(): class Box: pass`.

### method-under-a-block

The reference takes a `def` under an `if` or a `try` in a class body for a module function and looks
for `module.name`. It is a method, so `object.name` passes it by name.
`class C:` then `if windows:` and `def kill(self): self.send(9)`.

### passed-in-the-class-body

The reference looks for `.name` for a method, so it misses the plain name that the class body reads.
The method is passed by name there.
`value = property(getx)` or `dispatch[0] = load_none`.

### read-of-another-binding

The reference matches names as written: a local, a parameter or another object that is spelled like
the function counts as passing it. The rule follows the binding.
`def detach(box): run(box)` beside `detach = ["x"]` and `use(*detach)` in another function.

### read-through-a-re-export

The reference does not follow a re-export, so it misses a load through the module that imports the
function again. The rule resolves it to the definition.
`from .signals import register` in `pkg/runner.py` and `old = pkg.runner.register` elsewhere.

## short-functions

### bound-another-way

The reference reports a definition whose name is also bound in another way in the same scope, under a
block: a fallback for an optional import, or one definition per branch. No use of the name can be
replaced by the body, so the rule leaves every such definition alone.
`if WINDOWS:` `def getproxies(): return registry()` and an `else:` with a second definition.

### compound-statement-in-the-body

The reference does not count `def`, `class` or `try`/`except*` among the compound statements, and the
definition exempts a function with any compound statement directly in its body.
A decorator factory, `def factory(x): def wrap(f): return f` and `return wrap`.

### imported-by-a-star

The reference does not count a star import as an import of the name. The definition exempts a
module function another module imports, and a star import is one.
`from .helpers import *` beside `def require(name)` in `helpers.py`.

### nested-under-a-block

The reference calls a function nested only when it is a direct child of a function body. One under an
`if` or a `try` there is nested all the same, and no other module can import it.
`def f():` then `if x:` and `def pick(): return 1`.

### use-of-another-binding

The reference counts calls and reads by spelling, so a second function, a local or an import with the
same name adds calls or reads to this one. The rule counts only those bound to this definition.
Two methods that each define `def build(): return 1` and call it once.

## sql-text

### f-string-piece

The reference walks into an f-string and reports a literal piece of it beside the f-string, or
after a hole. The rule reads an f-string as one text, so SQL that starts after a hole is not SQL
text and one f-string is one finding.
`f'INSERT INTO "t" VALUES({name})'`

### later-string-on-the-line

The reference reports each different SQL text of a line. The definition asks for one finding per
line, and the rule reports the first.
`expected = ["CREATE TABLE t(t)", "INSERT INTO t VALUES(1)"]`

### listen-statement

The reference has no shape for `LISTEN`, which the definition lists. The rule takes it in upper case
and as the whole statement.
`await connection.execute(f"LISTEN {channel}")`

## untyped-collections

### any-in-signature

The reference also reports `Any` in a signature and in the annotation of a variable. The rule
reports bare collections only and leaves `Any` to `no-any`, so that one `Any` is one finding.
`def load(value: Any) -> None:`

## unused

The comparison is made before the exemptions of the rule are applied, and the reference is vulture at
confidence 60 with no ignore options.

### export-added-later

The reference reads `__all__` only from the assignment of a list or a tuple. The rule also reads the
names that a module adds to it later, because a star import passes them on too.
`__all__.extend(["makedirs", "removedirs", "renames"])`

### name-as-written

The reference prints the NFKC form of a name, which is what CPython keeps. The rule compares and
prints the name as it is written.
`µ = 2` is reported as `µ` (U+00B5), not as `μ` (U+03BC).

### noqa-comment

The reference is silent about a line with a bare `# noqa`, or with one that lists its own code for the
kind of name, F401 for an import or F841 for a variable. Any other code leaves the finding. seedbed has
no inline suppressions: an exception is an entry of the allow table.
`import java.lang  # noqa: F401`

### quoted-type

The reference does not look inside strings. The rule counts a name in a quoted type as read where
Python's typing reads it: an annotation, a type argument of a base class and the calls that take a
type, such as `cast` and `TypeVar`.
`ForwardRef("TypeParamsAlias1", owner=TypeParamsSample)`

### unreachable-code

The reference also reports code that cannot run. The rule is about names that nothing reads.
`return 1` then `log()` on the next line.
