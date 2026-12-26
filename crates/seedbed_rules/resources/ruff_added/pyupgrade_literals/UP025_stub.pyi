from typing import TypeVar, cast

T = TypeVar("T", bound=u"int")
S = TypeVar("S", u"a", u"b")
cast(u"int", 1)
x: u"int"
y = u"a"
