from copy import copy, deepcopy
from os import environ

copy(environ)
copy(x=environ)
copy(environ, 1)
copy(*environ)
deepcopy(environ)
x: "copy(environ)"
