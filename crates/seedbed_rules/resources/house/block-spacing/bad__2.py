async def f(x):
    a = 1
    for i in x:
        pass
    a = 2
    async for i in x:
        pass
    a = 3
    while x:
        pass
    a = 4
    with x:
        pass
    a = 5
    async with x:
        pass
    a = 6
    try:
        pass
    finally:
        pass
    a = 7
    try:
        pass
    except* ValueError:
        pass
    a = 8
    match x:
        case _:
            pass
    a = 9
