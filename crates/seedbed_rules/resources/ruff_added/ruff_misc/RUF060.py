import builtins

a = 1
a in []
a not in ()
a in {}
a in ""
a in b""
a in f""
a in f"" f""
a in "" f""
a in "x" f""
a in f"{''}"
a in f"{b''}"
a in f"{''!r}"
a in f"{''=}"
a in f"{''}{f''}"
a in f"{x}"
a in set()
a in set([])
a in frozenset(set(()))
a in list([])
a in set([], 1)
a in set(x=1)
a in str(object="")
a in builtins.dict()
a in set(*[])
a in set([1])
a == []
a in [] == []
x: "a in []"


def shadowed(list):
    a in list()
