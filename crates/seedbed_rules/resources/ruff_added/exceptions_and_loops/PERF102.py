def rebound_after_use(table):
    for k in table.keys():
        table[k] = True
    for k, v in table.items():
        print(v)


def rebound_after_nothing(table):
    for k in table:
        pass
    for k, v in table.items():
        print(v)


def rebound_after_delete(table):
    k = 1
    print(k)
    del k
    for k, v in table.items():
        print(v)


def used_by_delete(table):
    for k, v in table.items():
        print(v)
    del k


def comprehensions(table):
    return [v for _, v in table.items()]
