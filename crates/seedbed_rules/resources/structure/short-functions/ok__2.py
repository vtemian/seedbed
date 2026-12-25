def three():
    value = 1
    other = 2
    return value + other


def looping(items):
    for item in items:
        print(item)


def waiting(queue):
    while queue:
        queue.pop()


def choosing(value):
    if value:
        print(value)


def guarded():
    try:
        print()
    except ValueError:
        pass


def grouped():
    try:
        print()
    except* ValueError:
        pass


def managed(lock):
    with lock:
        print()


def matching(value):
    match value:
        case 1:
            print()


async def streaming(source):
    async for item in source:
        print(item)


async def entering(lock):
    async with lock:
        print()


def defining():
    def inner(a):
        print(a)
        print(a)
        print(a)

    return inner


def classing():
    class Inner:
        pass


def nothing():
    pass


def later():
    """Later."""
    ...


def empty():
    """Nothing."""


def abstract():
    raise NotImplementedError


def abstract_with_reason():
    raise NotImplementedError("later")


def __getattr__(name):
    return name


class Box:
    def size(self):
        return 1

    if True:

        def width(self):
            return self.size()


def read():
    return 1


def twice():
    return 2


def uncalled():
    return 3


def in_arm():
    return 4


def descend(value):
    return descend(value - 1)


three(), looping([]), waiting([]), choosing(1), guarded(), grouped()
managed(None), matching(1), streaming(None), entering(None), defining(), classing()
nothing(), later(), empty(), abstract(), abstract_with_reason(), __getattr__("a")
TABLE = [read]
read()
twice()
twice()
Box().width()

match TABLE:
    case []:
        in_arm()
