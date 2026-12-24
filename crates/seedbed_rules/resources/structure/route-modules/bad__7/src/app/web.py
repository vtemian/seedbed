from starlette.responses import JSONResponse


def error_response(status, message):
    return JSONResponse({"error": message}, status_code=status)
