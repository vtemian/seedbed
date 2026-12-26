from other import Bar, Baz, Foo


class Unknown(Foo["x y"]):
    pass


class Known(list["x y"]):
    pass


class Nested(Foo[list["x y"]]):
    pass


class Undefined(Foo["Missing"], list["Absent"]):
    pass


class Unread(Foo["Bar"], list["Baz"]):
    pass
