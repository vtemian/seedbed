import json

from starlette.responses import JSONResponse

from app.features.shop import cart

LIMIT = 3


async def show(request):
    return JSONResponse(cart.load(request, LIMIT))


def total(rows):
    return sum(rows)


class Basket:
    def add(self, row):
        return row


if json:
    def later(request):
        return JSONResponse([])
