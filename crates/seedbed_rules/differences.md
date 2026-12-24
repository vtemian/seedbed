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
