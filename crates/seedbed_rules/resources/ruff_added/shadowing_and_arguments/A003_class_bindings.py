class Loop:
    for id in y:
        pass
    id: int


class Before:
    for list in y:
        pass
    global list


class Declared:
    global dict
    dict = dict
    dict


class Deleted:
    type = 1
    del type


class Annotated:
    set: int
    set = set

    len = 1
    len: int
    len


class Unbound:
    print = 1
    del print
    print: int


class Method:
    def f(self):
        del self.id

    def id(self):
        pass

    del id


class Captured:
    match y:
        case {**map}:
            pass
        case [*tuple]:
            pass
        case int:
            pass
    print(map, tuple, int)
    int: str
    print(int)
