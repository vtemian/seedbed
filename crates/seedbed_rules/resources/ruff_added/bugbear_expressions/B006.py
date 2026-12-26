from typing import Annotated, Optional, Sequence, Union


def early(a: Later = [], b: Later.thing = {}):
    pass


def later_annotation(a: Mapping[str, int] = {}):
    pass


from collections.abc import Mapping


def calls(a=list[int](), b=dict(), c=[1].copy(), d=(1, []), e=(x for x in ()), f=(y := [])):
    pass


def annotations(
    a: Optional[Sequence[int]] = [],
    b: Union[int, str] = [],
    c: Union[int, list] = [],
    d: Annotated[Sequence[int], 1] = [],
    e: Sequence[int] | None = [],
    f: "Sequence[int]" = [],
    *,
    g: None = [],
    h=[],
    i,
):
    pass


async def asynchronous(a={}):
    pass


value = lambda a=[]: a
