def one(value):
    from typing import cast as sure

    return sure(int, value)


try:
    from typing_extensions import cast
except ImportError:
    from typing import cast

held = cast(int, 1)
