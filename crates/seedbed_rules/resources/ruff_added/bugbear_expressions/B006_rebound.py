from collections import OrderedDict
from typing import Mapping, Optional, Sequence


def outer():
    def immutable(a: Sequence[int] = [], b: Mapping[int, int] = {}):
        pass

    def mutable(a=OrderedDict(), b=list()):
        pass

    def called(a: Sequence[int] = foo(), b=bar()):
        pass

    def optional(a: int = None, b: Optional[int] = None):
        pass

    Sequence = 1
    Mapping = 1
    OrderedDict = 1
    list = 1
    int = 1
    Optional = 1


k = lambda a=OrderedDict(): a
