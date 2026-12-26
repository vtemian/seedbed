import math

_ = lambda a, /: f()
_ = lambda *, a: f()
_ = lambda a, /, b: f(b)
_ = lambda a=1: f(a)
_ = lambda a, /, b=1: f()
_ = lambda a: f(x=a)
_ = lambda **k: f(k=k)
_ = lambda **k: f(**k)
_ = lambda *a, **k: f(*a, **k)
_ = lambda x: x.method(x)
_ = lambda: math.pi.hex()
_ = lambda: f()()
_ = lambda: f().g()
_ = lambda: (lambda z: z)()
_ = lambda x: (lambda x: x)(x)
_ = lambda: (g := f)()
_ = lambda x: [x for x in y](x)
_ = lambda x: [i for i in x](x)
_ = (lambda: f())
value: "Annotated[int, lambda x: int(x)]"


def defaulted():
    local = print
    _ = lambda a: local(a)
