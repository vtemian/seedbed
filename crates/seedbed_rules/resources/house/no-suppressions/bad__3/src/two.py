# noqa top
class A:
    x = 1  # noqa field
    # noqa above
    @wraps(
        go  # noqa decorator
    )
    def go(self):  # noqa signature
        pass  # noqa last
    # noqa after

    def stop(self):
        pass  # noqa stop


def outer():  # noqa outer
    async def inner():
        # noqa body
        pass  # noqa tail

    pass  # noqa between
# noqa end
