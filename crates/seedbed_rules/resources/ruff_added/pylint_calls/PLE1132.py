func(a=1, **{"a": 2})
func(**{"a": 1, "a": 2})
func(**{"a": 1}, **{"a": 2})
func(**{"a": 1}, a=1)
func(a=1, b=2)
func(**{b"a": 1, a: 2, 1: 3}, **other)
func(**{"a" "b": 1}, ab=2)


@decorate(a=1, **{"a": 2})
class C(B, a=1, **{"a": 2}):
    pass


x: "func(a=1, **{'a': 2})" = 1
