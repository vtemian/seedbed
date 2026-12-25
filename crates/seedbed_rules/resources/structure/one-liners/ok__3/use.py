import helpers
from helpers import imported


def register(table):
    table.add(imported)
    table.add(helpers.dotted)
