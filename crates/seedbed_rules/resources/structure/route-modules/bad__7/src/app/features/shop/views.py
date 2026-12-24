from http import HTTPStatus

from fastapi import HTTPException, Response, status
from fastapi.responses import JSONResponse
from starlette import responses

from app import web
from app.web import error_response as refuse


def show(request):
    match request.method:
        case "a":
            return refuse(409, "busy")
        case "b":
            return web.error_response(status=409, message=f"busy {request}")
        case "c":
            return JSONResponse({"error": "missing"}, status_code=404)
        case "d":
            return responses.PlainTextResponse("missing", 404)
        case "e":
            return Response(content="missing", status_code=status.HTTP_404_NOT_FOUND)
        case "f":
            return HTTPException(400, "bad")
        case "g":
            return JSONResponse({"detail": "gone"}, HTTPStatus.GONE)
        case "h":
            return responses.HTMLResponse("broken", status_code=HTTPStatus.BAD_GATEWAY.value)
