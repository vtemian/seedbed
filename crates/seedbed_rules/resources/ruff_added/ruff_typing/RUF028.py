import a  # fmt: skip
# fmt: skip
import b


@decorator
# fmt: off
def function():
    pass


@decorator
# fmt: on
class Class:
    pass


x = [
    1,  # fmt: off
    2,  # fmt: skip
    # fmt: on
]

call(
    # fmt: off
    a,
)

if x:  # fmt: skip
    pass
elif y:  # fmt: on
    pass
else:  # fmt: off
    pass

if x:
    pass
    # fmt: off
else:
    pass

if x:
    pass
# fmt: off
else:
    pass

for x in y:
    pass
  # yapf: disable
else:
    pass

while x:
    pass
# fmt: off
else:
    pass

try:
    pass
# fmt: off
except ValueError:
    pass
    # fmt: off
except TypeError:
    pass
# fmt: off
finally:
    pass

match x:
    # fmt: off
    case 1:  # fmt: skip
        pass
    case [a,  # fmt: skip
          b]:
        pass


def f(a,  # fmt: skip
      b):  # fmt: off
    x = (1 +  # fmt: on
         2)
    return x  # fmt: on
    # fmt: off


class C(
    Base,  # fmt: off
):  # fmt: skip
    pass  # noqa # fmt:skip


with a as b:  # fmt: skip
    pass  # fmt:  off

x = 1
# fmt: on
y = 2  #fmt:off
# fmt: off
