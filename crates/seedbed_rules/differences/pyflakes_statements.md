# Differences from ruff: pyflakes_statements

## yield-outside-function

### twice-in-the-base-of-a-stub

In a stub, ruff puts off reading the bases of a class and runs the check when it puts them off and
again when it reads them. It reports `class C((yield)): ...` in a `.pyi` file twice at the same place.
seedbed reports it once.
