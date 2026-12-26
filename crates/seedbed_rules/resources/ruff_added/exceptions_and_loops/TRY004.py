def chains(value):
    if isinstance(value, int):
        pass
    elif issubclass(value, str):
        raise ValueError
    elif value:
        raise ValueError
    else:
        raise ValueError


def nested(value, other):
    if other:
        if isinstance(value, int):
            raise ValueError
    if callable(value) and not isinstance(value, str):
        if isinstance(value, int):
            raise KeyError
        else:
            raise RuntimeError("x y")


def leaving(value):
    if isinstance(value, int):
        for item in value:
            break
        raise ValueError


def qualified(value):
    import builtins

    if isinstance(value, int):
        raise builtins.ValueError
