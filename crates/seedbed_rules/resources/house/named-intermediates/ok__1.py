a = (b and c).name
d = b or c
e = f(b or c)
g = h[i or 0]
j = k.l or {}
m = (n if o else p).q
r = lambda x: x.get("a")
s = lambda x: append(x)
t = lambda x: [x.append(1)]
u = v.__len__()
w = __getattr__("x")
x = y.__getitem__


class Z:
    def __getitem__(self, key):
        return self.data[key]
