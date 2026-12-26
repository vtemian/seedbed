from typing import no_type_check


@no_type_check
def unchecked(a: A, b: "not a type") -> B:
    C


try:

    @decorator
    def decorated(a: miss) -> gone:
        body

    @other
    class Base(parent):
        attribute

    a: a
    b: List["b"]
    c: "c"
    d = lambda: later
    e = [each for each in now]
except NameError:
    pass

try:
    try:
        within
    except ValueError:
        handler
    else:
        otherwise
except (NameError, KeyError):
    outside


def tries():
    try:
        local
        try:
            nested
        except NameError:
            pass

        def inner():
            deferred
    except NameError:
        pass


@declared
def declares():
    global declared


class Declares(declared_base):
    global declared_base


for x in y:
    pass
else:

    def removes():
        x = 1
        del x
        print(x)


def caught():
    try:
        pass
    except E as caught:
        pass
    caught += 1
