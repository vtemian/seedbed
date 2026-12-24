def nested_for(a):
    for x0 in a:
        for x1 in a:
            for x2 in a:
                for x3 in a:
                    for x4 in a:
                        pass
    if a:
        pass


def nested_while(a):
    while a:
        while a:
            while a:
                while a:
                    while a:
                        pass
    if a:
        pass


async def nested_async_for(a):
    async for x0 in a:
        async for x1 in a:
            async for x2 in a:
                async for x3 in a:
                    async for x4 in a:
                        pass
    if a:
        pass
