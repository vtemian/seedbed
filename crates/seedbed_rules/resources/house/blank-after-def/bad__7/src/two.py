class A:
    def go(self):

        pass

    def stop(self):

        pass


def outer():
    def inner():

        pass

    def other():

        pass

    return inner, other
