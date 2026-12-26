for x in [x for x in y]:
    pass
for x in [z for z in x]:
    pass
for x in [x for _ in y]:
    pass
for x in lambda x: x:
    pass
for x in (x, lambda x: x):
    pass
for x in (lambda x: x, x):
    pass
for x in lambda y: x:
    pass
for a[i] in i:
    pass
for i, items in enumerate(items):
    pass
