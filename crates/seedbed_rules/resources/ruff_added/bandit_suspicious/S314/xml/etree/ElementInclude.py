from . import ElementTree
from .ElementTree import fromstring


def load(path):
    ElementTree.parse(path)
    return fromstring(path)
