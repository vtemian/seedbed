def run(payload_text, flag):
    message = f"x {payload_text}"
    logger.info(message)
    joined = "a" + str(message)
    logger.info(joined)
    items = [joined, 1]
    logger.info(items[0])
    copy = repr({"k": items})
    logger.info(copy)
    chosen = copy if flag else ""
    logger.info(chosen)
    fallback = flag or payload_text
    logger.info(fallback)
    first, second = payload_text, 1
    logger.info(second)
    total: str = payload_text
    total += "."
    logger.info(total)
    if walrus := payload_text:
        logger.info(walrus)
    logger.info((*joined,))
