## undefined-name

### a-parenthesized-annotation

`(name): int` without a value does not make `name` local, so a later read is a global read. ruff
binds the name anyway and reports it as undefined. seedbed reads it as CPython does, which after a
star import makes it a name the star may give.

### a-mangled-global

Inside `class Foo`, `global __x` declares the module name `_Foo__x`. ruff does not mangle the
declaration and reports a read of `_Foo__x` as undefined.

### after-an-unchecked-function

ruff looks again at every lambda and then every loop once the file is read and stays in the
context of the last one. When that one is in a `@no_type_check` function, ruff drops every undefined
name of the file: after `@no_type_check` and `def f(xs): return sorted(xs, key=lambda x: x)`, a bare
`missing` at module level is not reported.

### a-private-name-read-in-a-class

Inside `class A`, Python reads `__MSG` as `_A__MSG`, so `__MSG = "x"` at module level does not bind it
and the read raises `NameError`. ruff does not mangle the read and takes the module name.

## redefined-while-unused

### a-definition-that-declares-itself-global

For `def f(): global f`, or a class whose body holds `global` with its own name, ruff first adds a
module binding for the declaration and then reports the definition as redefining it. There is only
one definition.

### a-global-after-its-assignment

In `x = 1` or `import x` followed by `global x`, ruff counts the `global` statement as a new
definition of `x` and reports it as redefining the first. The statement defines nothing, and CPython
refuses the assignment (`name 'x' is assigned to before global declaration`). The same holds for
`(x := 1)` before `global x`.

## unused-annotation

### a-parenthesized-annotation

`(x): int` in a function neither binds `x` nor makes it local, so there is no unused local. ruff
reports one.

## unused-import

### a-private-name-read-in-a-class

After `from mod import __helper`, a read of `__helper` inside `class A` is a read of `_A__helper`, so
nothing uses the import. ruff does not mangle the read and counts it as a use.

## unused-variable

### a-dict-spread-into-a-typing-call

ruff never visits the operand of `**` in a call of `cast`, `NewType` or `TypeAliasType`, so after
`TypeAliasType(**kwargs)` it reports `kwargs` as unused although the call reads it.

## undefined-local-with-import-star-usage

### a-parenthesized-annotation

See `undefined-name`: ruff reports the read as undefined, seedbed as a name the star may give.
