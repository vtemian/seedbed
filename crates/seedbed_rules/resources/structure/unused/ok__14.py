import attr
import attrs
import pydantic.dataclasses
from django.contrib.auth.models import AbstractBaseUser
from django.contrib.gis.db import models as gis
from pydantic import RootModel
from rest_framework import serializers


class Account(AbstractBaseUser):
    first = 1


class Place(gis.Model):
    second = gis.PointField()


class Names(RootModel[list[str]]):
    third = 1


@pydantic.dataclasses.dataclass
class Data:
    fourth: int


@attrs.define
class Defined:
    fifth: int = 0


@attrs.frozen(kw_only=True)
class Frozen:
    sixth: int


@attr.s
class Old:
    seventh = attr.ib()


@attr.define
class Newer:
    eighth: int


@attr.attrs(slots=True)
class Oldest:
    ninth = attr.ib()


class Plain(serializers.BaseSerializer):
    tenth = 1


class Login(serializers.Serializer):
    eleventh = serializers.CharField()


class Linked(serializers.HyperlinkedModelSerializer):
    twelfth = serializers.CharField()


class Many(serializers.ListSerializer):
    thirteenth = 1


class Row(serializers.ModelSerializer):
    fourteenth = serializers.CharField()


print(Account, Place, Names, Data, Defined, Frozen, Old, Newer, Oldest)
print(Plain, Login, Linked, Many, Row)
