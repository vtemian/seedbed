import abc


class Meta(type):
    def method(self):
        pass


class Subscripted(type[int]):
    def method(self):
        pass


class Called(type(object)):
    def method(anything):
        pass


class Static:
    @staticmethod
    def static(value):
        pass

    @abc.abstractclassmethod
    def made(self):
        pass


type = 1
staticmethod = 1
abc = 1
