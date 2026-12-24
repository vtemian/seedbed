try:
    import simplejson as json
except ImportError:
    import json

try:
    import unittest as testing
except ImportError:
    import unittest2 as testing

try:
    from logging import Formatter
except ImportError:
    from vendored.logging import Formatter


class Encoder(json.JSONEncoder):
    def default(self, value: object) -> str:
        return str(value)


class Check(testing.TestCase):
    def test_nothing(self) -> None:
        return None


class Plain(Formatter):
    def format(self, record: object) -> str:
        return str(record)
