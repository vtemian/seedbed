import logging.handlers
from unittest import TestCase


class Mail(logging.handlers.SMTPHandler):
    def emit(self):
        return 1


class Checks(TestCase):
    maxDiff = None

    def setUp(self):
        return Mail


print(Checks)
