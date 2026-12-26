class Annotated:
    __eq__: object


class AnnotatedHash:
    def __eq__(self, other): ...

    __hash__: None = None


class Tuple:
    __eq__, __ne__ = None, None


class Chained:
    __eq__ = other = None


class Async:
    async def __eq__(self, other): ...


class HashInBranch:
    def __eq__(self, other): ...

    if True:
        pass
    else:
        def __hash__(self): ...


class Outer:
    class Inner:
        def __eq__(self, other): ...

    def method(self):
        def __eq__(self, other): ...
