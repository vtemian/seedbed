import builtins
from contextlib import suppress


class Custom(Exception):
    pass


Custom()
builtins.ValueError("x")
(TypeError("y"))
ExceptionGroup("z", [])
PythonFinalizationError()
EncodingWarning()
NotAnError()
ValueError
x = KeyError()


def shadowed(ValueError):
    ValueError()
