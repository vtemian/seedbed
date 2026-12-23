async def flat(rows):
    if rows:
        print(1)
    for row in rows:
        print(row)
    async for row in rows:
        print(row)
    while rows:
        rows.pop()
    try:
        print(2)
    except ValueError:
        print(3)
    try:
        print(4)
    except* ValueError:
        print(5)
    with rows:
        print(6)
    async with rows:
        print(7)
    match rows:
        case _:
            print(8)
