import os
import sys
from typing import NoReturn


def stop() -> NoReturn:
    raise SystemExit


class Stopper:
    @staticmethod
    def stop() -> NoReturn:
        raise SystemExit


def before(x):
    if x:
        return 1
    sys.exit()


def by_annotation(x):
    if x:
        return 1
    stop()


def by_member(x):
    if x:
        return 1
    Stopper.stop()


def aborts(x):
    if x:
        return 1
    os.abort()


del os
del stop


def after(x):
    if x:
        return 1
    os.abort()


def after_annotation(x):
    if x:
        return 1
    stop()


sys = 1
Stopper = 1
