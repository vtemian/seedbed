def build():
    return 2


BUILT = build()


def use(factory):
    factory.build()
    print()
    print()
