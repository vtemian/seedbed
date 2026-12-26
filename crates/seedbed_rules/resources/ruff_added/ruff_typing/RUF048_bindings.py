from other import __version__


def function():
    map(int, __version__.split("."))
    map = 1


def element():
    map(int, __version__.split("."))
    int = 1


def shadowed():
    map = 1
    map(int, __version__.split("."))
