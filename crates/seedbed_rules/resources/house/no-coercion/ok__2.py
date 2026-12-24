def a(text, int, float):
    try:
        return int(text) + float(text)
    except ValueError:
        return 0


def b(text):
    try:
        return int(text)
    except KeyError:
        return 0


def c(text):
    try:
        return parse(text)
    except ValueError:
        return int(text)


def d(text):
    try:
        return int(text)
    finally:
        pass


def e(text, ValueError):
    try:
        return int(text)
    except ValueError:
        return 0
