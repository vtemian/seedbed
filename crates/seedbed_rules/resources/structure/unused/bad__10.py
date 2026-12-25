from django.db import models


class Meta:
    ordering = 1


class Plain:
    class Meta:
        verbose = 2


class Entry(models.Model):
    class Options:
        abstract = 3


def make():
    class Meta:
        local = 4


print(Plain, Entry, make)
