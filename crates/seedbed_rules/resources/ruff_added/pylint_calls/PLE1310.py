from typing import Literal

"hello".strip("ll")
b"hello".rstrip(b"aa")
"hello".lstrip(b"aa")
"hello".strip("ab" "ca")
"hello".strip(f"aa")
"hello".strip(*("aa",))
"hello".strip(chars="aa")
"hello".split("aa")

first = "abc"
first.strip("aa")
second = b"abc"
second.strip(b"aa")
third: str
third.strip("aa")
fourth: bytes = 1
fourth.strip(b"aa")
fifth = 1
fifth.strip("aa")
sixth = "a"
sixth = "b"
sixth.strip("aa")
seventh = str(1)
seventh.strip("aa")
left, (right, other) = "a", ("b", b"c")
right.strip("aa")
other.strip(b"aa")
with "text" as entered:
    entered.strip("aa")
if walrus := "x":
    walrus.strip("aa")
again = "abc"
again = again.strip("aa")
once = once.strip("aa")


def typed(value: str, data: "str", items: str | None, *rest: str, **more: bytes) -> None:
    value.strip("aa")
    data.strip("aa")
    items.strip("aa")
    rest.strip("aa")
    more.strip(b"aa")
    late.strip("aa")
    later.strip("aa")


def returns() -> str:
    return ""


returns.strip("aa")
late = "x"
later = "x"
later = "y"
quoted: "Literal['aa'.strip('aa')]" = 1
