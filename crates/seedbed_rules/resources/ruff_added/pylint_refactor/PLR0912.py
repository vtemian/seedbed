def a():
    if x:
        pass
    else:
        if y:
            pass
        elif z:
            pass
    for x in y:
        pass
    else:
        pass


async def b():
    async with x:
        async for y in z:
            pass
        else:
            pass
    try:
        pass
    except* A:
        pass
    else:
        pass
    finally:
        pass
    while x:
        pass


def c():
    def d():
        if a:
            pass

    class E:
        if a:
            pass

    match x:
        case 1:
            pass
        case 2:
            pass
        case 3:
            pass
        case 4:
            pass
        case _:
            pass
