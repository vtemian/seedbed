class Length:
    def __len__(self):
        if self.a:
            return True
        if self.b:
            return True if self.c else 1
        if self.d:
            return 1 if self.c else 1.0
        if self.e:
            return -x
        if self.f:
            return +True
        if self.g:
            return ~1
        if self.h:
            return ~1.0
        if self.i:
            return not x
        if self.j:
            return 1 + 2
        if self.k:
            return 1 / 2
        if self.l:
            return 1 + "a"
        if self.m:
            return "a" % x
        if self.n:
            return 1 % x
        if self.o:
            return x + 1
        if self.p:
            return 1 or x
        if self.q:
            return 1 or True
        if self.r:
            return (1 if x else "a") + 1
        if self.s:
            return (y := "s")
        if self.t:
            return 1 << True
        if self.u:
            return True & True
        if self.v:
            return 2**2.0
        if self.w:
            return []
        if self.x:
            return f"{x}"
        if self.y:
            return len(x)
        if self.z:
            return 1 if a else b"" if c else 2
        return 0


class Text:
    def __str__(self):
        if self.a:
            return "a" + "b"
        if self.b:
            return "a" * 2
        if self.c:
            return 2 * "a"
        if self.d:
            return "a" - "b"
        if self.e:
            return "a" "b" f"c"
        if self.f:
            return b"a" + b"b"
        if self.g:
            return str(x) + "a"
        return None
