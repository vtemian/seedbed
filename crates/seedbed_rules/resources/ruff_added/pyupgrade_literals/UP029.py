from builtins import str
from builtins import str
int = 1
from builtins import int
from builtins import list as list
from builtins import dict, map as other, zip
from io import *
from six import *
from builtins import *
from .builtins import chr
bytes: type
from builtins import bytes

if str:
    from builtins import max
else:
    from builtins import max

del min
from builtins import min


def scoped():
    from builtins import str, pow


class Scoped:
    from builtins import str
