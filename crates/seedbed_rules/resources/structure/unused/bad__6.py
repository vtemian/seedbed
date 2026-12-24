def built():
    return 1


def stored():
    return 2


def printed(values):
    total = 1
    spare = 2
    print("%(total)s" % values, "{spare}".format(spare=3))


def third(target):
    return hasattr(target, "stored", 1), getattr(target, "bui" + "lt")


setattr(printed, "third", 1)
