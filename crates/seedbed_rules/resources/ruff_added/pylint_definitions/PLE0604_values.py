import builtins
import multiprocessing

__all__ = x = 1
y = __all__ = 2
__all__, z = 3
__all__ += (w := "a")
__all__ += (v := ["a", 1])
__all__ = [t for t in "ab"]
__all__ = tuple()
__all__ = list({"a", 1})
__all__ = builtins.list["str"](["a"])
__all__ = list(x)
__all__ = set(["a"])
__all__ = tuple(a=1)
__all__ = multiprocessing.__all__ + __all__ + ["a"]
__all__ = 1 - ("a",) | [b"x"]
__all__ = ["a" "b", f"c"]
__all__ = [*x]
__all__ = {"a"}
__all__ = ("a" if x else "b")
__all__ = x
__all__: list[str]
__all__: list[str] = None
if x:
    __all__ = None


def f():
    global __all__
    __all__ = 1


class C:
    __all__ = 1


list = 1
__all__ = list(["a"])
