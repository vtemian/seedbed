def conditional_del(x):
    if x is None:
        del x
    for x in y:
        pass


def plain_del(x):
    del x
    for x in y:
        pass


def inner_annotation(x):
    def g():
        x: int
        for x in y:
            pass


def inner_annotation_with(x):
    def g():
        x: int
        with a as x:
            pass


def class_annotation(x):
    class C:
        x: int
        for x in y:
            pass


def own_annotation(x):
    x: int
    for x in y:
        pass


def del_in_handler(x):
    try:
        pass
    except E:
        del x
    for x in y:
        pass


def non_ascii_dummy(_é):
    for _é in y:
        pass


def dummy(_x, _):
    for _x in y:
        pass
    for _ in y:
        pass
