__all__ = []


def f(module):
    for a in module:
        if a not in module:
            __all__.append(a)


def g(module):
    for a in module:
        if a not in module:
            names.append(a)


names = []
