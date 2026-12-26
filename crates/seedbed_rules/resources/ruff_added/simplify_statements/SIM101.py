if isinstance(a, int) or isinstance(a, float) or x or isinstance(a, str) or isinstance(a, bytes):
    pass
if isinstance(a.b(), int) or isinstance(a.b(), float):
    pass
if isinstance(a, int) or isinstance(b, float) or isinstance(a, str):
    pass
if isinstance(a, int, x) or isinstance(a, float):
    pass

quoted: "isinstance(a, B) or isinstance(a, C)"
cast("isinstance(a, B) or isinstance(a, C)", a)
