import collections
from typing import cast as convert

for _x in []:
    _x = 1
for _x_ in []:
    _x_ = 1
for *_, b in []:
    _ = 1
for x in []:
    x += [1]
    x -= {1}
    x |= {}
    x &= set()
    x ^= collections.deque()
    x += list[int]()
    x += 1
    x *= []
    x += ()
    x += foo()
for x in []:
    x = convert(int, x)
for x in []:
    x = y = convert(int, x)
for x in []:
    y = x = convert(int, x)
for x in []:
    x = convert(int, y)
for x in []:
    (x := 1)
for x in []:
    if x:
        pass
    elif x:
        x = 1
    else:
        x = 2
    while x:
        x = 3
    try:
        x = 4
    except E:
        x = 5
    else:
        x = 6
    finally:
        x = 7
    match x:
        case 1:
            x = 8
    with a as (b, [x]):
        pass
else:
    x = 9
with a as x, b as x:
    pass
with a as x, b as y:
    x, *y = 1
for x.y[0] in []:
    x . y [ 0 ] = 1
    x.y[1] = 1
for x in []:
    del x
    import x
    for x.y in []:
        pass
