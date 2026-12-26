def f():
    if a:
        return True
    return False


def g():
    for x in y:
        if a:
            return False
        return True


def h():
    if a:
        pass
    elif b:
        return 1 == 1
    else:
        return False


def i():
    if a:
        pass
    elif b:
        return False
    else:
        return True


def j():
    try:
        pass
    except E:
        if a:
            return True
        return False


if a:
    return True
return False
