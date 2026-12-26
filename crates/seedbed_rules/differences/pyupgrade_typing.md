# Differences from ruff: pyupgrade_typing

## non-pep604-annotation-union

### annotation-of-several-strings

Ruff misses a `Union` inside an annotation written as several adjacent strings. All the names it
parses out of such an annotation share one position, so the name `Union` resolves as the last name
read there. This is a bug in ruff. `x: "Union[int" ", str]"`.

## non-pep604-annotation-optional

### annotation-of-several-strings

Ruff misses an `Optional` inside an annotation written as several adjacent strings, for the same
reason. `x: "Optional[" "str]"`.
