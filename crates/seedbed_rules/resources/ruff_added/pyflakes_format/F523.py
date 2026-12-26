from typing import Annotated

x = y = 0
"{0} {0:{1}}".format(1, 2, 3)
"{} {}".format(1, *x, 3, 4)
"{a[0].b}".format(1, a=2)
"\N{BULLET} {}".format(1, 2)
"\\N{a}".format(1, a=2)
"{:%H:%M}".format(x, y)
"{+1}".format(1)
"{a..}".format(1)
"{:{a..}}".format(1)
"{:{:{}}}".format(1)
"{!!}".format(1)
b"{}".format(1, 2)
f"{x}{{}}".format(1)
"".format(1, **x)
str.format("{}", 1, 2)

quoted: Annotated[int, "Annotated[int, '{}'.format(1, 2)]"]
