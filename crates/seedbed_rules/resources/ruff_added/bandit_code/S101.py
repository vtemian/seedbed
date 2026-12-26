import typing
import typing as t
from typing import TYPE_CHECKING
from typing_extensions import TYPE_CHECKING as CHECKING

assert True
if TYPE_CHECKING:
    assert True

    def inside():
        assert True
elif CHECKING:
    assert True
else:
    assert True
    if TYPE_CHECKING:
        assert True
if CHECKING:
    assert True
if t.TYPE_CHECKING:
    assert True
if not TYPE_CHECKING:
    assert True
if other.TYPE_CHECKING:
    assert True
if False:
    assert True
if TYPE_CHECKING and x:
    assert True
while TYPE_CHECKING:
    assert True
if x:
    pass
elif TYPE_CHECKING:
    assert True
x = 1; assert x
def f():
    "doc"; assert x, "message"
