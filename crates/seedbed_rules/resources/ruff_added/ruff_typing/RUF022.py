__all__: list[str] = ["b", "a"]
__all__ += ("B", "a", "A_B")
__all__.extend(["a10", "a2"])
__all__.extend(["a02", "a1"])
__all__ = ["b" "c", "a"]
__all__ = [f"b", "a"]
__all__ = [b"b", "a"]
__all__ = ["a", *["c", "b"]]
__all__ = x = ["b", "a"]
__all__ = {"b", "a"}
__all__ = ["A", "a", "AB", "Ab", "_a", "_A", "é", "É", "a b", "ab", "x 2", "x10"]
__all__ = ["a", "a"]


def function():
    global __all__
    __all__ = ["b", "a"]


class Class:
    __all__ = ["b", "a"]


if True:
    __all__ = [
        "b",
        "a",
    ]

__all__ = "b", "a"
