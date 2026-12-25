def f(x):
    if x:
        return 1

    z = 2
    # why
    if x:
        pass
    # done
    y = 3

    if x:
        pass
    elif y:
        pass
    else:
        pass

    w = 1
    def g():
        pass
    return y
