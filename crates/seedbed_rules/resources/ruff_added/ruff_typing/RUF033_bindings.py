from dataclasses import dataclass


@dataclass
class First:
    def __post_init__(self, a=1):
        pass


dataclass = 1


@dataclass
class Second:
    def __post_init__(self, a=1):
        pass


from dataclasses import dataclass


class Outer:
    del dataclass

    @dataclass
    class Inner:
        def __post_init__(self, a=1):
            pass
