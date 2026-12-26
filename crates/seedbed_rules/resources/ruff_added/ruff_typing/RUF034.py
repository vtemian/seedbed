x = a if b else (a)
x = 1.0 if b else 1.00
x = 1 if b else 1.0
x = 0x10 if b else 16
x = True if b else 1
x = "ab" if b else "a" "b"
x = b"a" if b else "a"
x = f(a, k=1) if b else f(a, k=1)
x = f(a, k=1) if b else f(a, j=1)
x = f(*a) if b else f(*a)
x = a.b[1:2] if b else a.b[1:2]
x = a[1:] if b else a[:1]
x = {**a, 1: 2} if b else {1: a, **2}
x = [i for i in a if i] if b else [i for i in a if i]
x = (lambda a: a) if b else (lambda a: a)
x = (lambda a, /: a) if b else (lambda a: a)
x = (lambda *, a=1: a) if b else (lambda *, a=1: a)
x = f"{a!r:>3}" if b else f"{a!r:>3}"
x = f"{a}" if b else f"{a!s}"
x = f"{a}" "b" if b else f"{a}b"
x = f"{a=}" if b else f"{a=}"
x = a < b < c if b else a < b <= c
x = -a if b else +a
x = (await a) if b else (await a)
x = None if b else ...
x: "a if b else a"
