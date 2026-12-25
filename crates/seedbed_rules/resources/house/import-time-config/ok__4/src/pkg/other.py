from .local import settings
from .config.extra import settings as extra

FIRST = settings.name
SECOND = extra.name


def later():
    from .config import settings

    return settings.name
