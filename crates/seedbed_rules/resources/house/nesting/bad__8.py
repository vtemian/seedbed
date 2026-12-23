async def first(rows):
    if rows:
        async with rows as file:
            print(file)
