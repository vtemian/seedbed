def wrapped(function):
    def call():
        return function()

    result = call()
    print(result)
    return result


def outer():
    def wrapped():
        return 1

    value = wrapped()
    print(value)
    return value


def shadow(box):
    value = box.wrapped()
    print(value)
    return value
