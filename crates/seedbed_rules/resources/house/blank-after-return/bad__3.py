def f(x, items):
    for item in items:
        pass
    else:
        return 1
    a = 1

    while x:
        if x:
            pass
        elif a:
            return 2
    a = 2

    try:
        pass
    except ValueError:
        return 3
    a = 3

    try:
        pass
    finally:
        with x:
            return 4
    a = 4

    match x:
        case 1:
            return 5
        case _:
            pass
    a = 5
