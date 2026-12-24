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

## names

### name-as-written

The reference prints the NFKC form of a name, which is what CPython keeps. The rule compares and
prints the name as it is written.
`µ = 2` is reported as `µ` (U+00B5), not as `μ` (U+03BC).

### parameter-line

The reference reports a parameter on the line of its `def` or `lambda`. The rule reports it on the
line where it is written.
`def compare(` then `    a,` on the next line.

## no-comments

The reference prints the comment alone. The rule says `comment: <text>`, so `REWORDED` in
`tools/rules/expected.py` puts that prefix on the reference's messages before the comparison.

### suppression-comment

The reference reports a suppression comment here and again in `check_noqa.py`. The rule leaves it
to `no-suppressions`, so that one comment is one finding.

`import os  # noqa: F401`

## untyped-collections

### any-in-signature

The reference also reports `Any` in a signature and in the annotation of a variable. The rule
reports bare collections only and leaves `Any` to `no-any`, so that one `Any` is one finding.
`def load(value: Any) -> None:`
