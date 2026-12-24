import typing
from http import HTTPStatus

from fastapi import HTTPException, Response, status
from fastapi.responses import JSONResponse

if typing.TYPE_CHECKING:
    from starlette.requests import Request


async def show(request: Request) -> Response:
    try:
        return JSONResponse({"error": "none"}, status_code=200)
    except KeyError as error:
        raise HTTPException(401, str(error), {"WWW-Authenticate": "Bearer"}) from error


async def find(request: Request) -> Response:
    if request.method == "HEAD":
        raise HTTPException(401, headers={"WWW-Authenticate": "Bearer"})
    if request.method == "PUT":
        raise HTTPException
    if request.method == "GET":
        return Response("", status_code=status.HTTP_404_NOT_FOUND)
    if request.method == "PATCH":
        return Response("made", HTTPStatus.CREATED)
    print("missing", 404)

    return Response("found", status.HTTP_200_OK, media_type="text/plain")
