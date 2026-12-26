try:
    pass
except 1:
    pass
except (1, "a", *(2, 3), *[4], *a.b, *(c + (5,))):
    pass
except (A,) + (B, 1) + d + (e + f):
    pass
try:
    pass
except (x.y, z[0], w(), 2 if a else 3):
    pass
