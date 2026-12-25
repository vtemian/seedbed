"module"
x = 1
"attribute"

class A:
    y = 1
    "field"

    def go(self):
        pass
        "stray"


class B:
    y = 1
    "field"


def outer():
    async def inner():
        pass
        "stray"

    pass
    "stray"
