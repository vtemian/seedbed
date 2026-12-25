from fastapi import Request
from fastapi.responses import JSONResponse

from backend.features.payment import messages, receipts
from backend.kernel.web import BUSY, error_response


async def payments(user: str) -> list[str] | JSONResponse:
    found = receipts.load(user)
    if not found:
        return error_response(409, messages.NOT_SET_UP)

    return found


async def webhook(request: Request) -> JSONResponse | None:
    field = request.headers.get("field", "name")
    if field:
        return error_response(400, messages.PROBLEMS.get(field, messages.PROBLEMS["name"]))

    return error_response(409, BUSY)
