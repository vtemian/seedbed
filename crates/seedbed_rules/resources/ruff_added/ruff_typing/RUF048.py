import package

__version__ = "1.0"
map(int, __version__.split("."))
map(int, package.__version__.split(sep="."))
map(int, __version__.split(".", 1))
map(int, __version__.split("-"))
map(int, __version__.split(b"."))
map(int, __version__.rsplit("."))
map(int, __version__.split("."), strict=True)
list(map(int, (__version__).split(("."))))
x: "map(int, __version__.split('.'))"
