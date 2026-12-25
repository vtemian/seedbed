import shop.stock.store as store
from shop.stock import missing


def count(items):
    return store.load(items) + missing
