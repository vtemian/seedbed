from os import path as joined

LIMIT: int = 1


class Story:
    title = ""

    class Meta:
        ordering = ()

    def save(self):
        local = 1
        return local


def helper():
    def inner():
        return 1

    return inner


if LIMIT:
    TOGGLED = LIMIT
type Alias = int
