from backend.kernel.settings import settings
from backend.kernel import settings as module
import backend.kernel.settings
from backend.kernel.settings import settings as read

A = settings()
B = module.settings().name
C = backend.kernel.settings.settings()
D = read().x
E = [x for x in settings().items]


def f(a=settings().a):
    return settings()


h = lambda a=settings(): a
