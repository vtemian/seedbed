import abc
import enum
from abc import ABCMeta, abstractmethod


class Meta(type):
    pass


class Deeper(Meta):
    def method(cls):
        pass

    def other(self):
        pass


class Generic(type[int]):
    def method(self):
        pass


class Called(type(object)):
    def method(anything):
        pass


class Factory(make()):
    def method(this):
        pass


class Enumeration(enum.EnumType):
    def method(self):
        pass


class Signature(object):
    def __new__(cls, name: str, bases: tuple, attrs: dict[str, int], **kwargs):
        pass

    def method(this):
        pass


class Generics:
    def method[T](this, value: T):
        pass

    def __class_getitem__(self, item):
        pass

    @abc.abstractclassmethod
    def made(self):
        pass

    @abc.abstractstaticmethod
    def free(value):
        pass

    @classmethod()
    def called(self):
        pass

    def star(*args):
        pass

    def keyword(*, this):
        pass

    def only(this, /):
        pass

    lambdas = lambda this: this

    for _ in range(1):

        def looped(this):
            pass


def outer():
    def plain(this):
        pass


def local_metaclasses():
    class Local(type):
        pass

    class Derived(Local):
        def method(cls):
            pass


def local_imports():
    from abc import ABCMeta, abstractclassmethod

    class Imported(ABCMeta):
        def method(cls):
            pass

        @abstractclassmethod
        def made(cls):
            pass
