def parameter(str: str):
    str.rstrip("abab")


def managed():
    with str() as text:
        pass
    text.rstrip("abab")


def outer():
    with str() as str:
        pass

    def inner():
        str.strip("aa")
