def outer():
    def inner():
        print >> y

    print = 1


def before():
    print >> y
    print = 1


def eager():
    class C:
        print >> y

    print = 1


if x:
    print = 1
    print >> y

for x in y:
    pass
else:
    print >>= 1


def deleted():
    del print
    print >> y


print >> y
del print
print >> y
