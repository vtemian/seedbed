from typing import overload
from typing_extensions import override

import typing


def f(id, /, list, *str, int, **dict):
    return lambda set: 1


class C:
    @override
    def f(self, id):
        pass

    @typing.overload
    def g(self, id):
        pass

    def h(self, _id, __doc__, print):
        pass


@overload
def k(str): ...


g = lambda id, *list, int=1, **dict: 0
h = "lambda str: 0"
y: "Callable[[], lambda max: 0]"
