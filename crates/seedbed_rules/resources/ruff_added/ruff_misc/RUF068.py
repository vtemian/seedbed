__all__ = ["a", "b", "a", "a"]
__all__ = ("a", "a")
__all__: list[str] = ["a", "a"]
__all__ += ["a", "a"]
__all__ -= ["a", "a"]
__all__.extend(["a", "a"])
__all__.extend(("a", x, x, "a"))
__all__.append(["a", "a"])
__all__.extend(["a", "a"], 1)
__all__ = other = ["a", "a"]
__all__ = {"a", "a"}
__all__ = [f"a", f"a", "b" "c", "bc", b"d", b"d"]
if True:
    __all__ = ["a", ("a")]
try:
    __all__ += ["a", "a"]
except ImportError:
    pass


def inner():
    __all__ = ["a", "a"]
    __all__.extend(["a", "a"])


class Body:
    __all__ = ["a", "a"]


[__all__.extend(["a", "a"]) for _ in ()]
lambda: __all__.extend(["a", "a"])
