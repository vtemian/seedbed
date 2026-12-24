def a(text):
    try:
        return int(text)
    except ValueError:
        return 0


def b(text):
    try:
        if text:
            return [float(part) for part in text]
    except (KeyError, TypeError) as error:
        return error


def c(text):
    try:
        return int(text)
    except* ValueError:
        return 0


try:
    PORT = int("80")
except TypeError:
    PORT = 0
