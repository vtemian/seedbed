import pytest
from pytest import raises

pytest.raises(ValueError, int, "a")
raises(ValueError, func=int)
raises(ValueError)
raises(ValueError, *args)
pytest.warns(UserWarning, print)
pytest.deprecated_call(print)
pytest.deprecated_call()

with pytest.raises(ValueError, int, "a"):
    pass

with open("a") as f, pytest.raises(ValueError, int):
    pass

with (pytest.raises(ValueError, int)):
    pass

with pytest.raises(ValueError, int).match("a"):
    pass

with other(pytest.raises(ValueError, int)):
    pass


async def run():
    async with pytest.raises(ValueError, int):
        pass


x: "pytest.raises(ValueError, int)"
