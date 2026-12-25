import collections.abc
from typing import Annotated, Literal, NamedTuple, TypeAlias, TypedDict
from typing import NewType, TypeAliasType, TypeForm, TypeVar, cast
from typing import List as Renamed
from mypy_extensions import Arg, VarArg

x = None

a: TypeAlias = "(x == None)"
NamedTuple("N", [("f", "(x == None)"), ("g", int)])
NamedTuple("N", f="(x == None)")
NamedTuple("N", **{"f": "(x == None)"})
TypedDict("T", {"f": "(x == None)"})
TypedDict("T", f="(x == None)")
TypedDict("T", None, f="(x == None)")
TypedDict("T", {}, f="(x == None)")
TypedDict("T", total="(x == None)")
TypedDict("T", extra_items="(x == None)")
TypedDict[{"f": "(x == None)"}]


class Extra(TypedDict, extra_items="(x == None)"):
    pass


list["(x == None)"]()
dict["(x == None)", int]
Renamed["(x == None)"]
collections.abc.Callable[["(x == None)"], "(x == None)"]
Annotated["(x == None)", "(x == None)"]
Literal["(x == None)"]
list[Literal["(x == None)"]]
list["(x == None)"] = 1
list["(x == None)"][0] = 1
other["(x == None)"]
cast("(x == None)", x)
TypeVar("V", "(x == None)", bound="(x == None)")
NewType("W", "(x == None)")
TypeAliasType("Z", "(x == None)", type_params=("(x == None)",))
TypeForm("(x == None)")
Arg("(x == None)", "n")
VarArg(type="(x == None)")


def inside():
    list["(x == None)"]
    return f"{list['(x == None)']}"
