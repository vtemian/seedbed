class Shape:
    def method(self):
        super.method()

    @classmethod
    def build(cls):
        super.build()

    @staticmethod
    def check():
        super.check()

    def __new__(cls):
        super.__new__(cls)

    def nested(self):
        def inner():
            super.nested()
        return lambda: super.nested()

    def shadowed(self, super):
        super.shadowed()

    super.body


def function():
    super.function()


class Quoted:
    def method(self) -> "super.Kind":
        value: "super.Kind" = super.method()
