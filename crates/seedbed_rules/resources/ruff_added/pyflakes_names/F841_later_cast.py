def f():
    try:
        pass
    except E as cast:
        pass
    cast("int", 1)


def g():
    from typing import cast

    try:
        pass
    except E as cast:
        pass
    return cast("int", 1)
