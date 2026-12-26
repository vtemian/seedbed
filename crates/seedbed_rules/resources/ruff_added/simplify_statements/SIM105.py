try:
    a()
except a.b():
    pass

try:
    a()
except (A, b.C):
    ...

try:
    a()
except:
    pass

