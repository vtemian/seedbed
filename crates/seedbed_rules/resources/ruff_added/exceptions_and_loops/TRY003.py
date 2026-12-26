def messages(value):
    raise ValueError(f"{value = }")


def joined(value):
    raise ValueError("one" f"{value}" "two\tthree")


def escaped(value):
    raise ValueError("a\x20b")


def raw_text(value):
    raise ValueError(r"a\tb")


def specification(value):
    raise ValueError(f"{value: >10}")


def doubled(value):
    raise ValueError(f"{{x}}{value}")


def missing(value):
    raise NotImplementedError("not here yet")
