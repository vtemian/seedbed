from fastapi import HTTPException

from app.errors import RefusedError
from app.features.shop import messages


async def show(limit: int, name: str):
    if limit == 1:
        raise RefusedError("no basket")
    if limit == 2:
        raise RefusedError(f"no {name}")
    if limit == 3:
        raise RefusedError(reason="no basket")
    if limit == 4:
        raise HTTPException(404, "é missing")
    if limit == 5:
        raise HTTPException(status_code=404, detail="missing")
    if limit == 6:
        raise HTTPException(404, detail={"error": "missing"})
    if limit == 7:
        raise RefusedError("no " + name)
    if limit == 8:
        raise RefusedError("no %s" % name)
    if limit == 9:
        raise RefusedError("no {}".format(name)) from None
    if limit == 10:
        raise RefusedError(messages.EMPTY if name else "no name")
    if limit == 11:
        raise RefusedError(name or "no name")

    def nested():
        raise RefusedError("deep")

    return nested
