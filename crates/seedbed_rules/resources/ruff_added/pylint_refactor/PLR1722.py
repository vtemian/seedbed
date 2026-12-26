import builtins
from builtins import quit as stop

exit()
quit(1)
builtins.exit()
stop()
print(exit)
value: "exit()"


def f():
    quit()


def g(exit):
    exit()
