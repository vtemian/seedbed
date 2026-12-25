from .config import settings
from . import config
from .config import settings as near

FIRST = settings.name
SECOND = config.settings.name
THIRD = near()
FOURTH = getattr(settings, "name")
