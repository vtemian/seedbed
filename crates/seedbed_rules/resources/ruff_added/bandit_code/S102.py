import builtins
from builtins import exec as run

builtins.exec("1")
run("1")
(exec)("1")
x.exec("1")
eval("1")


def shadowed(exec):
    exec("1")


def later():
    exec = print
    exec("1")


class Holder:
    exec("1")
    value: "exec('1')"


def quoted(a: "exec('2')") -> "Literal[exec('3')]":
    pass
