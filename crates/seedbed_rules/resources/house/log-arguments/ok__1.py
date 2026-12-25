def run(page_text, result, reply, message, exc, line, data, detail):
    logger.info("%s", excerpt(page_text))
    logger.info("%d", len(page_text))
    logger.info("%s", redact.excerpt(page_text))
    logger.info("%s", digest(page_text))
    print(page_text)
    dialog.info(page_text)
    math.log(10, result.error)
    logger.setLevel(page_text)
    logger.info(reply, message, exc, line, data, detail)
    logger.error("done", exc_info=False)
    logger.error("done", exc_info=None)
    logger.info(page_text == "x", not page_text)
    logger.info("a" if page_text else "b")
    logger.info(result.error.code)
    value = 1
    logger.info(value)
    value = page_text
    value = excerpt(value)
    logger.info(value)
    held = page_text

    def inner(held):
        logger.info(held)

    logger.info(outputs, stdout_bytes, textual)
