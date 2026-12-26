def read_only():
    global read
    print(read)


def conditional_delete(flag):
    global removed
    if flag:
        del removed


def plain_delete():
    global gone
    del gone


def augmented():
    global counted
    counted += 1


def imported():
    global os
    import os


def walrus():
    global found, inside
    [found := value for value in range(3)]
    if (inside := 1):
        pass


def handled():
    global error
    try:
        pass
    except ValueError as error:
        pass


def bound_before():
    early = 1
    global early
    return early


def twice():
    global doubled
    global doubled


def nested():
    global kept
    def inner():
        kept = 1
    return inner


class Holder:
    global held


global at_module
