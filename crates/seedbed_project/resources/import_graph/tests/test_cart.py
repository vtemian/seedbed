from shop.cart import price, total
from .... import beyond


def test_total():
    assert price.total([]) == total([])
