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

The reference is silent about a line that ends in `# noqa`. seedbed has no inline suppressions: an
exception is an entry of the allow table.
`import java.lang  # noqa: F401`

### quoted-type

The reference does not look inside strings. The rule counts a name in a quoted type as read where
Python's typing reads it: an annotation, a type argument of a base class and the calls that take a
type, such as `cast` and `TypeVar`.
`ForwardRef("TypeParamsAlias1", owner=TypeParamsSample)`

### unreachable-code

The reference also reports code that cannot run. The rule is about names that nothing reads.
`return 1` then `log()` on the next line.
