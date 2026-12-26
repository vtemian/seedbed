# Differences from ruff: pycodestyle_lines

## invalid-escape-sequence

### reported-twice

A bug in ruff. It reads some strings inside a quoted annotation a second time and reports the same
escape twice at the same place. When annotations are evaluated (a target below 3.14 without
`from __future__ import annotations`), `b: "x['\d']"` gives two W605 at line 1, column 8. When they are
deferred it still happens where the inner string is itself a type, as in `a: "'\d'"`, and in
`cast("x['\d']", 1)`. seedbed reports each escape once, and the entry covers only a place where it does.
