## undefined-name

### a-parenthesized-annotation

`(name): int` without a value does not make `name` local, so a later read is a global read. ruff
binds the name anyway and reports it as undefined. seedbed reads it as CPython does, which after a
star import makes it a name the star may give.

### a-mangled-global

Inside `class Foo`, `global __x` declares the module name `_Foo__x`. ruff does not mangle the
declaration and reports a read of `_Foo__x` as undefined.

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

## unused-variable

### a-dict-spread-into-a-typing-call

ruff never visits the operand of `**` in a call of `cast`, `NewType` or `TypeAliasType`, so after
`TypeAliasType(**kwargs)` it reports `kwargs` as unused although the call reads it.

## undefined-local-with-import-star-usage

### a-parenthesized-annotation

See `undefined-name`: ruff reports the read as undefined, seedbed as a name the star may give.
