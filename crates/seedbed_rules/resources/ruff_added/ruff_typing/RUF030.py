import builtins

assert True, print("a")
assert True, builtins.print()
assert True, (print("b"))
assert True, f"{print('c')}"


def function(print):
    assert True, print("d")
