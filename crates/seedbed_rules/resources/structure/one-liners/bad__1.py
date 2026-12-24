def double(value):
    return value * 2


async def fetch(url):
    return await url.read()


def store(item, into):
    into.append(item)


def assign(config):
    config.ready = True


def refuse():
    raise ValueError("no")


def loader():
    import os


class Shape:
    def area(self):
        return self.side**2

    class Inner:
        def título(self):
            return "inner"


if True:

    def guarded():
        return 1


def __half():
    return 0.5


def outer():
    def inner():
        return 1

    return inner()


double(3)
store(1, [])
Shape().area()
