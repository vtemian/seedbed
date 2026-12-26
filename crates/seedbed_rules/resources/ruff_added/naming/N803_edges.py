from typing import Annotated, override

apply = lambda Value, *Args, **Kwargs: Value
quoted: "Annotated[int, lambda Inside: 1]" = 1


def spread(A: int = 1, /, B=2, *C, D, **E):
    pass


class Child:
    @override
    def take(self, Name):
        pass


@override
def outside(Name):
    pass
