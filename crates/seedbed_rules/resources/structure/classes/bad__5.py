from django.db import models
from django.db.models import TextChoices as Words
from django.forms import Form


class Status(Words):
    OPEN = "open"

    @property
    def is_open(self) -> bool:
        return self == Status.OPEN


class Level(models.IntegerChoices):
    LOW = 1

    def up(self) -> int:
        return self + 1


class Order(models.Model):
    class Meta:
        ordering = ["id"]

        def describe(self) -> str:
            return "order"

    class Config:
        pass

    def save(self) -> None:
        class Meta:
            pass


class Meta:
    pass


class OrderForm(Form):
    class Meta:
        fields = ["id"]


class Refund(Order):
    class Meta(OrderForm.Meta):
        pass


class Return(Order):
    class Meta(Other):
        pass
