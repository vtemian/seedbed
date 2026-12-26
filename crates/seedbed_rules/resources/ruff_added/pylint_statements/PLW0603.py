def rebound():
    global first
    global first, second
    first = 1
    first = 2
    second += 1
    del second


def not_direct():
    global target
    target, other = 1, 2
    for target in other:
        pass
    with other as target:
        pass
    print(target := 2)


def definitions():
    global made, Made, path, alias, member
    def made():
        pass
    class Made:
        pass
    import path
    import os.path as alias
    from os import member


global module_level
module_level = 1


class Holder:
    global held
    held = 1

    def method(self):
        held = 2
        return held


class Mangled:
    def method(self):
        global __hidden
        __hidden = 1


def outer():
    global shared
    def inner():
        shared = 1
    if inner:
        try:
            pass
        except ValueError:
            global late
    late = 1
