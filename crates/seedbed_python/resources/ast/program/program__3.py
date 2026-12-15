class Base:
    pass


class Mixin(object):
    x = 1


class Point(Base, Mixin, metaclass=type, flag=True):
    def __init__(self, x, y=0):
        self.x = x
        self.y = y

    def __repr__(self):
        return "Point(%r, %r)" % (self.x, self.y)

    @property
    def norm(self):
        return (self.x ** 2 + self.y ** 2) ** 0.5

    @staticmethod
    def origin():
        return Point(0, 0)

    @classmethod
    def make(cls, *values):
        return cls(*values)


class Empty():
    ...


@dataclass
class Decorated(Base):
    value: int = 0
    name: str = "x"
