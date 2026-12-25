from django.conf import settings


USER = settings.AUTH_USER_MODEL
OTHER = getattr(settings, "AUTH_USER_MODEL")
settings.NEW = 1
present = hasattr(settings, "X")
late = lambda: settings.LATE
type Alias = settings.Alias


def plain():
    return settings.DEBUG


class Model:
    def method(self):
        return settings.DEBUG


def shadowed(settings):
    value = settings.X

    class Body:
        size = settings.SIZE
