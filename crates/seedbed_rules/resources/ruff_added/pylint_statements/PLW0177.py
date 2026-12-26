import math
import numpy as np
from math import nan as missing

x == math.nan
x < missing < np.NaN
x in (math.nan,)
x == float("NaN")
x == float(" -nan ")
x == float("inf")
x == float(b"nan")
x == float("nan", 1)
x == float(x="nan")
float("nan") == float("nan")
math.nan
value: "int if x == math.nan else str"

match x:
    case math.nan:
        pass
    case [np.nan]:
        pass
    case np.NAN | 1:
        pass
    case float("nan"):
        pass
