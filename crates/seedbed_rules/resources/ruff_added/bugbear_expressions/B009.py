import builtins

getattr(x, "a b")
getattr(x, "class")
getattr(x, "match")
getattr(x, "__private")
getattr(x, "__dunder__")
getattr(*x, "a")
getattr(x, "a", None)
getattr(x, f"a")
getattr(x, b"a")
getattr(x, "a" "b")
getattr(x, name="a")
builtins.getattr(x, "a")
getattr(x, "ﬁ")


def shadow(getattr):
    getattr(x, "a")


quoted: "getattr(x, 'a')"
quoted_near: "getattr(x, 'a', None)"
