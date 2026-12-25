import shop
from shop import Gone, Row

from .models import Order


class Sandboxes:
    def open(self) -> None:
        print(self)

    class Lease:
        pass


@shop.models.dataclass
class Limits(Row):
    most: int

    def left(self) -> int:
        return self.most

    def spent(self) -> int:
        return self.number


class Refund(shop.Order):
    class Meta(shop.Order.Meta):
        pass

    def pay(self) -> None:
        print(self)


class Return(Order):
    class Meta(Order.Meta):
        pass


class Lost(Gone):
    def find(self) -> None:
        print(self)
