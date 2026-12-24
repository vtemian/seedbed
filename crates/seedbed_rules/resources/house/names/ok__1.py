_ = gettext
for _ in range(3):
    pass
__ = 1


class A:
    def __init__(self):
        self.__x__ = 1

    def __eq__(self, _):
        return True
