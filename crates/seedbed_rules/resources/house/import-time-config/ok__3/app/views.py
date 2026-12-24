from backend.kernel import settings
from backend.kernel.settings import settings as read

Kind = settings.Settings
accessor = read


def later():
    return read().x
