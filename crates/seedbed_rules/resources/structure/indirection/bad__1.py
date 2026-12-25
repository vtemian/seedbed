import asyncio


def entry(order):
    first(order)
    total = second(order)
    third(order)
    return total + fourth(order)


def first(order):
    order.open()
    record(order)


def record(order):
    order.log.append(order.number)
    order.log.flush()


def second(order):
    order.lock()
    return price(order)


def price(order):
    if order.free:
        return 0
    return order.total


def third(order):
    rate = rate_of(order)
    order.apply(rate)


def rate_of(order):
    order.refresh()
    return order.rate


def fourth(order):
    weight: int = weight_of(order)
    return weight * 2


def weight_of(order):
    order.measure()
    return order.weight


@asyncio.coroutine
async def café(order):
    await opened(order)


async def opened(order):
    await order.lock()
    await saved(order)
    reply = await sent(order)
    order.keep(reply)
    return await closed(order)


async def saved(order):
    await order.save()
    await order.flush()


async def sent(order):
    await order.pack()
    return await order.send()


async def closed(order):
    async with order.channel() as channel:
        return await channel.close()


one = 1
