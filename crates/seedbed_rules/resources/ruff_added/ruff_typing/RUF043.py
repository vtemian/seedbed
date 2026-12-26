import pytest
from pytest import raises

pytest.raises(ValueError, match="a.b")
raises(ValueError, match="a\\.b")
raises(ValueError, match="a\\sb")
raises(ValueError, match="a\x2eb")
raises(ValueError, match="a" r"b.")
raises(ValueError, match=r"a" "b.")
raises(ValueError, match="a" "b.")
raises(ValueError, match=("a|b"))
raises(ValueError, match=f"a.b")
raises(ValueError, match=b"a.b")
raises(ValueError, "a.b")
raises(ValueError, match="a]}b\\")
raises(ValueError, match="""a
b?""")
x: "raises(ValueError, match='a.b')"
x: "list[raises(ValueError, match='a.b')]"
