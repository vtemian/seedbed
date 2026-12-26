try:
    pass
except A as err:
    if x:
        raise B
    elif y:
        raise C()
    else:
        raise err
    for a in b:
        raise D
    else:
        raise E
    while c:
        raise F
    with d:
        raise G
    match e:
        case 1:
            raise H
    try:
        raise I
    finally:
        raise J

    def f():
        raise K

    class L:
        raise M
    raise N from None
    raise
except:
    raise O
