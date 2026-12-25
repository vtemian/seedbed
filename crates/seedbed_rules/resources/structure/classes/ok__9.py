from django.contrib.auth.models import AbstractBaseUser
from django.contrib.gis.db import models
from pydantic import RootModel
from rest_framework import serializers


class Account(AbstractBaseUser):
    def label(self):
        return self.pk


class Place(models.Model):
    class Meta:
        ordering = ("pk",)

    def label(self):
        return self.pk


class Names(RootModel[list[str]]):
    pass


class Login(serializers.Serializer):
    def validate(self, attrs):
        return attrs


class Plain(serializers.BaseSerializer):
    def to_representation(self, instance):
        return instance


class Many(serializers.ListSerializer):
    def update(self, instance, validated_data):
        return instance


class Linked(serializers.HyperlinkedModelSerializer):
    class Meta:
        fields = ("url",)
