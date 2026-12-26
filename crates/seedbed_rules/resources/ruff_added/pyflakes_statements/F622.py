*a, *b = c
(*a, *b) = c
[*a, *b, *d] = c
[*a, (*b, *c)] = d
x = *a, *b = c
for *a, *b in c:
    pass
with d as (*a, *b):
    pass
[0 for *a, *b in c]
(*a, b), *d = c
*a, = *b, *c
f(*a, *b)
x = [*a, *b]
match x:
    case [*a, b]:
        pass
async def f():
    async for [*a, *b] in c:
        pass
