try:
    pass
except A:
    pass
except (A, A, b.c):
    pass
except b.c:
    pass
except (d().e, d().e):
    pass
except (f):
    pass
