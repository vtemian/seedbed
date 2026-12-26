def later():
    type("")
    type = 1
    type("")


def base():
    class Old(object):
        pass

    object = 1

    class New(object):
        pass


del type
type("")
