def outer():
    def inner():
        pass
    class C:
        def m(self): return 1
    return inner
