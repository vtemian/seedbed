# Differences from ruff: shadowing_and_arguments

## unused-lambda-argument

### locals-in-a-lambda-of-a-class

`lambda a: locals()` hands `a` on through `locals()`, and ruff leaves such a lambda alone in a module
or a function. Inside a class it puts a scope for `__class__` around the body and marks that scope as
the one that calls `locals()`, so it reports `a`.
