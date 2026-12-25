from enum import auto

from django.db import models


class Kind(models.TextChoices):
    TEXT = "text", "Text"
    IMAGE = ("image", "Image")
    VIDEO = auto()


class Post(models.Model):
    kind = models.CharField(choices=Kind.choices)
