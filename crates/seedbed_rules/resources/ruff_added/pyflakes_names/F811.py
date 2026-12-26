import os
import path
import error
import shadowed
import inner
import case
import guard
from m import first


def replaces():
    global os
    os = 1


class Holder:
    global path
    path = 1


try:
    pass
except A as error:
    pass


def caught():
    pass


try:
    pass
except A as caught:
    pass


held = 1
try:
    pass
except A as held:
    pass


def nested():
    try:
        pass
    except A as shadowed:
        pass
    if shadowed:
        import inner
    elif (guard := 1):
        guard


def makes():
    global Made

    class Made:
        pass


def Made():
    pass


def itself():
    global itself


class Itself:
    global Itself


match held:
    case [case]:
        pass

(__all__, first) = 2, 3
__all__ = []


@overload
def late():
    pass


late = 1
from typing import overload

if held:
    pass
elif (walrus := import_it()):
    def walrus():
        pass


@overload
def inside(kind: 1):
    from typing_extensions import overload as overload


def imports():
    import first
    global first
