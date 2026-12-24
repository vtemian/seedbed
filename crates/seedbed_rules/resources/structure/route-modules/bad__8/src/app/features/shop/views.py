from fastapi import HTTPException
from fastapi.responses import JSONResponse, PlainTextResponse

from app.errors import RefusedError
from app.features.shop import messages


async def show(case: int, name: str, rows: list[str]):
    if case == 0:
        raise HTTPException(400, detail=["Order not found"])
    if case == 1:
        raise HTTPException(400, detail=[{"msg": "Order not found"}])
    if case == 2:
        raise HTTPException(400, ("Order", name))
    if case == 3:
        return JSONResponse({"errors": ["Order not found"]}, status_code=400)
    if case == 4:
        return JSONResponse({"error": {"text": "Order not found"}}, status_code=400)
    if case == 5:
        return JSONResponse({"data": [{"message": "Order not found"}]}, status_code=400)
    if case == 6:
        return JSONResponse({**{"title": "Order not found"}}, status_code=400)
    if case == 7:
        return JSONResponse(dict(error="Order not found"), status_code=400)
    if case == 8:
        return JSONResponse(dict({"reason": "Order not found"}), status_code=400)
    if case == 9:
        raise HTTPException(400, detail=", ".join(["Order", "missing"]))
    if case == 10:
        raise HTTPException(400, detail=[f"no {row}" for row in rows])
    if case == 11:
        raise HTTPException(400, detail=", ".join(f"no {row}" for row in rows))
    if case == 12:
        raise HTTPException(400, detail=[*rows, "Order not found"])
    if case == 13:
        raise RefusedError(["Order not found"])
    if case == 14:
        raise RefusedError(errors={"Order not found"})
    if case == 15:
        return JSONResponse({"detail": "Order not found"}, status_code=404 if name else 409)
    if case == 16:
        return JSONResponse(["Order not found"], status_code=200 if name else 409)
    if case == 17:
        return PlainTextResponse("Order not found", 404 if name else 200 if rows else 201)
