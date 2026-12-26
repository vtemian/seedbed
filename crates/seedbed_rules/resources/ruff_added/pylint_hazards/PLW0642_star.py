from x import *


class C:
    @classmethod
    def f(cls):
        cls = 1

    @staticmethod
    def g(self):
        self = 1

    def h(self):
        self = 1
