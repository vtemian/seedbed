from dataclasses import dataclass

from django.db import models


class Order(models.Model):
    class Meta:
        abstract = True


@dataclass
class Row:
    number: int
