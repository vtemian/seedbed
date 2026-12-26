import builtins
from builtins import str as text

f"{str()}"
f"{f'{str()}'}"
f"{1:{int()}}"
f"{f'{1:{int()}}'}"
builtins.int(1)
text("a")
int(-1)
int(not 1)
bool(-1)
complex(real=1j)
str(x="a")
str(*["a"])
a: "int(1)"
b: "list[float(1.0)]"


def shadowed(int):
    return int(1)


str = 1
str("a")
