class Plain:
    __slots__ = "a"


class Formatted:
    other = __slots__ = f"a{x}"


class Annotated:
    __slots__: str = "a" "b"


class Fine:
    __slots__ = ("a",)
    __slots__: str
    __slots__ = b"a"
    __slots__ += "a"
    __slots__, other = "a", "b"

    if x:
        __slots__ = "a"

    def method(self):
        __slots__ = "a"


__slots__ = "a"
