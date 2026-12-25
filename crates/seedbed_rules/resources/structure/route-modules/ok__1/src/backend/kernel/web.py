from collections.abc import Callable
from dataclasses import dataclass

from fastapi.responses import JSONResponse

NO_CONTENT = 204
BUSY = "busy"


@dataclass(frozen=True)
class Route:
    method: str
    path: str
    handler: Callable[..., object]
    returns: object = None
    status: int = 200


def error_response(status: int, message: str) -> JSONResponse:
    return JSONResponse({"error": message}, status_code=status)
