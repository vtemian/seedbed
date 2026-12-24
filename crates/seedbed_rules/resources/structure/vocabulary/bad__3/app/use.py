async def paint(color):
    pairs = [(c, lambda: c == "rouge") for c in color]
    return await color(["vert", "énorme"])
