from fastapi import HTTPException
from fastapi.responses import JSONResponse, PlainTextResponse

from app.errors import RefusedError
from app.features.shop import messages


async def show(case: int, name: str, rows: list[str]):
    if case == 0:
        raise HTTPException(400, detail={"code": "not_found"})
    if case == 1:
        raise HTTPException(400, detail=[{"loc": ["body", "name"], "msg": messages.EMPTY, "type": "value_error"}])
    if case == 2:
        raise HTTPException(400, detail=[messages.EMPTY, name])
    if case == 3:
        return JSONResponse({"error": {"code": "not_found"}}, status_code=400)
    if case == 4:
        return JSONResponse([{"code": "not_found"}], status_code=400)
    if case == 5:
        return JSONResponse({"data": {"items": ["a"]}}, status_code=400)
    if case == 6:
        return JSONResponse(dict(code="not_found"), status_code=400)
    if case == 7:
        return JSONResponse(dict([("error", name)]), status_code=400)
    if case == 8:
        raise HTTPException(400, detail=", ".join(rows))
    if case == 9:
        raise HTTPException(400, detail=messages.SEPARATOR.join([messages.EMPTY]))
    if case == 10:
        raise RefusedError(fields=["name", "email"])
    if case == 11:
        return JSONResponse({"errors": ["Order not found"]}, status_code=200 if name else 201)
    if case == 12:
        return JSONResponse({"errors": ["Order not found"]})
