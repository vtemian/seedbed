from typing import Dict, Never, NoReturn, Union

from other import Foo


class Unknown(Foo["Never | int"]):
    pass


class UnknownUnion(Foo["Union[Never, int]"]):
    pass


class UnknownWritten(Foo[Never | int]):
    pass


class Known(Dict["Never | int", "Union[NoReturn, str]"]):
    pass


class Nested(Foo[Dict["Never | int", str]]):
    pass
