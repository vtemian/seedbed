from app import base
from app.stars import *
from .base import OTHER

LOCAL = ("D_TOKEN",)
STRIPPED_ENV = frozenset((*base.BASE, "API_TOKEN")) | {*OTHER} | frozenset(THIRD + LOCAL)
