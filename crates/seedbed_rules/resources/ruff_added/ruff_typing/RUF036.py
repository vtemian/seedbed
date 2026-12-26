import typing
from typing import Annotated, Literal, Optional, TypeAlias, TypeVar, Union, cast, NewType, TypedDict, NamedTuple

a: "None | int"
b: list["None | int"]
c = None | int
d: TypeAlias = None | int
f = Union[None, int]
g: Union[Union[None, int], str]
h: Union[(None, int), str]
i = list[None | int]
j = Annotated[None | int, None | int]
k = Literal[None | int]
l = cast(None | int, None | int)
m = cast("None | int", 1)
n = TypeVar("n", None | int, str, bound=None | str, default=None | str)
o = NewType("o", None | int)
p = TypedDict("p", {None | int: None | int})
q = isinstance(1, None | int)
r: Optional[None | int]
s: int | None | str
t: (None | int) | None


def function(x: None | int = None | int) -> None | int:
    y: int = None | int
    return None | int


u = TypedDict("u", x=None | int)
v = NamedTuple("v", [("x", None | int)])
w = typing.Dict[str, None | int]
x = dict[str, int | None | str]
from mypy_extensions import Arg, DefaultNamedArg
from typing import TypeAliasType
from typing_extensions import TypeForm

y = Arg(None | int, None | int)
z = DefaultNamedArg(type=None | int, name=None | int)
aa = TypeForm(None | int, None | int)
bb = TypeAliasType("bb", None | int, type_params=(None | int,))
cc = NamedTuple("cc", x=None | int, **{"y": None | int})
dd = NamedTuple("dd", [(None | int, int)], **other(None | int))
ee = TypedDict("ee", None, total=None | int, extra_items=None | int, other=None | int)
ff = TypedDict("ff", {}, other=None | int, **{None | int: None | int})
