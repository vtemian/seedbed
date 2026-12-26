foo(**{})
foo(**{"a": 1, "b": 2})
foo(**{"if": 1})
foo(**{"match": 1})
foo(**{"a b": 1})
foo(**{b"a": 1})
foo(**{f"a": 1})
foo(**{**x})
foo(**{**x, "a": 1})
foo(**{"é": 1})
foo(a=1, **{"a": 1})
foo(**({"a": 1}))
class C(**{"metaclass": M}): ...
x: "foo(**{'a': 1})"
