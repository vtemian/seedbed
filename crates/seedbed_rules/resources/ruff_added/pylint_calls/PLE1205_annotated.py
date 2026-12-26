def f():
    bytes: str
    bytes.log_x.info("%s", 1, 2)
    with open(x) as bytes:
        pass


def g():
    from flask import current_app as logger

    def inner():
        logger: str
        logger.log_x.info("%s", 1, 2)


def h():
    logger: str
    logger.info("%s", 1, 2)
