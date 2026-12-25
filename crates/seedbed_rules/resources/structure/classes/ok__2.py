from django import forms
from django.contrib.auth.models import AbstractUser
from django.db import models
from django.db.models import Model as Table
from django.views.generic import TemplateView
from rest_framework import serializers


class Order(Table):
    class Status(models.TextChoices):
        OPEN = "open", "Open"

    class Meta:
        ordering = ["id"]

    def close(self) -> None:
        self.save()


class Refund(Order):
    class Meta(Order.Meta):
        abstract = True


class Return(Refund):
    class Meta(object):
        "Options."

    if models:

        class Other(models.Manager):
            def open(self) -> None:
                self.all()


class User(AbstractUser):
    class Meta(AbstractUser.Meta):
        pass


class OrderForm(forms.ModelForm):
    class Meta:
        model = Order


class OrderSerializer(serializers.ModelSerializer[Order]):
    class Meta:
        fields = ["id"]


class Home(TemplateView):
    def get(self) -> None:
        print(self)
