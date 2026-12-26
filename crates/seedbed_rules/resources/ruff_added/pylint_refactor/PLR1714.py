import sys

a == "x" or a == "y" or b == 1 or a == "z"
a == "x" or a == "x"
a == "x" or a == "x" or a == "y"
a == b or a == c
a == b or c == a
a.b == 1 or a . b == 2
a.b == 1 or c.b == 2
a == foo() or a == 2
a == len() or a == 2
a == list() or a == 2
a == b[0] or a == 2
sys.platform == "a" or sys.platform == "b"
a == sys.version_info or a == 2
a == a or a == 2
a != 1 and a != 2 and a != 3
a != 1 or a != 2
(a == 1 or a == 2) and x
x or (a == 1) or (a == 2)
a == 1 < 2 or a == 3
value: "a == 1 or a == 2"
