from dataclasses import field


def by_name(item):
    return item.name


def in_table(value):
    return value


def returned():
    return 1


def as_decorator(function):
    return function


def aliased():
    return 2


def as_default():
    return 3


def in_lambda():
    return 4


def in_walrus():
    return 5


def in_factory():
    return []


def in_annotation():
    return int


def sorting(items):
    table = {"a": in_table}
    other = aliased
    if walrus := in_walrus:
        print(walrus, table, other)
    return sorted(items, key=by_name)


@as_decorator
def giving(value=as_default):
    make = lambda: in_lambda
    held = field(default_factory=in_factory)
    result: "in_annotation" = make, held
    print(result, value)
    return returned


def wrapping():
    def inner():
        return 1

    print()
    return inner


class Panel:
    def on_click(self):
        return 1

    def on_close(self):
        return 2

    def on_key(self):
        return 3

    listed = property(on_key)

    def bind(self, widget):
        widget.connect(self.on_click)
        widget.connect(Panel.on_close)
        return widget


class Drawing:
    def render(self):
        return "drawing"


def attach(anything):
    callback = anything.render
    return callback
