import pytest
from pytest import raises

self.assertRaises(Exception, f)
self.assertRaises(expected_exception=Exception, func=f)
self.assertRaises(exception=Exception, func=f)
self.assertRaises(Exception)
assertRaises(Exception, f)
pytest.raises(Exception, f)
pytest.raises(Exception, "x")
raises(expected_exception=BaseException, func=f)
with raises(Exception, match="x"):
    pass
with raises(Exception) as caught:
    pass
with self.assertRaises(Exception), raises(ValueError):
    pass
with (pytest.raises(Exception)):
    pass


quoted: "self.assertRaises(Exception, f)"
quoted_pytest: "pytest.raises(Exception, f)"
quoted_near: "pytest.raises(Exception, 'x')"
