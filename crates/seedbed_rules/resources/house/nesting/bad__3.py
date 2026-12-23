async def first(rows):
    if rows:
        async for row in rows:
            print(row)
