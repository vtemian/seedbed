import builtins

hasattr(x, "__call__")
builtins.getattr(x, "__call__", False)
getattr(x, "__call__")
getattr(x, "__call__", 1, 2)
hasattr(x, "__call__", 1)
hasattr(x, "__call__", key=1)
hasattr(x, "__CALL__")


def shadow(hasattr):
    hasattr(x, "__call__")


quoted: "hasattr(x, '__call__')"
quoted_get: "getattr(x, '__call__')"
