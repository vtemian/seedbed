from shop import Form, Meters, Model
from . import shapes


class Order(Form):
    def pay(self) -> None:
        print(self.side)


class Refund(Form):
    def pay(self) -> None:
        print(self.side)


class Return(shapes.Shape):
    def send(self) -> None:
        print(self.side)


class Row(Model):
    pass


class Lost(Meters):
    def tell(self) -> None:
        print(self)


class Outer(Exception):
    class Inner:
        pass
