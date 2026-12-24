from django.db import models


class Entry(models.Model):
    class Meta:
        ordering = ("title",)


class Child(Entry):
    class Meta:
        abstract: bool = True


print(Child)
