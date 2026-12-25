async def f():
    return """
    text
    """
    pass

def g():
    return 1
@wraps(g)
def h():
    return 2;
x = 1; y = 2
class A:
    def m(self): return 1
    n = 2
