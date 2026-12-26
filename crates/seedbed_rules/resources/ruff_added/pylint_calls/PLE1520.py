from functools import singledispatchmethod


class A:
    @singledispatchmethod
    def method(self, a):
        pass

    def outer(self):
        @singledispatchmethod
        def inner(a):
            pass


@ (singledispatchmethod)
def function(a):
    pass
