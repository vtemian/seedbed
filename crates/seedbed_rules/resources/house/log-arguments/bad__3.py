async def fetch(error_body, parts_text):
    try:
        await get()
    except Exception as failure:
        logger.exception("failed")
        logger.error("failed", exc_info=True)
        logger.info("%s", error_body.strip())
        logger.info(", ".join(parts_text), exc_info=failure)
    log.debug(*parts_text)
    log.debug(**context_text)
    for item in parts_text:
        logger.info(format(error_body))
