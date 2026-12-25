def outer():

    @wraps(outer)
    def inner():
        pass

    return inner


def more():

    @(
        outer
    )
    class A:
        pass
