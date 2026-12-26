def deleted_target(values):
    result = []
    for i in values:
        result.append(i + 1)
    del i


def whole(values):
    result = []
    for i in values:
        result.append(i + 1)
    return result


def read_between(values):
    result = []
    print(result)
    for i in values:
        if i:
            result.append(i + 1)
    return result


async def asynchronous(values):
    result: list[int] = []
    async for i in values:
        result.append(i)
    return result


def star_builtins(values):
    result = list()
    for i in values:
        result.append(i * 2)
