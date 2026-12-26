from builtins import len as ln


def f(x):
    if len(vars()):
        pass
    if ln(vars()):
        pass
    if ln([1]):
        pass
    y = vars()
    if len(y):
        pass


def deleted_in_a_branch(x):
    c = list(x)
    if x:
        del c
    if not len(c):
        pass


def deleted(x):
    c = list(x)
    del c
    if len(c):
        pass
