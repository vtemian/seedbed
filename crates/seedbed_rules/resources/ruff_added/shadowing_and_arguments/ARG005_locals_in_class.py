class A:
    def m(self): return lambda a: locals()
    def n(self): return lambda b: (c for c in locals())
    x = lambda d: locals()
    y = lambda e: lambda f: locals()


def g():
    return lambda h: locals()
