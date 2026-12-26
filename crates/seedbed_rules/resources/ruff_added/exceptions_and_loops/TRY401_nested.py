import logging

try:
    pass
except A as e:

    def f():
        logging.exception(e)

    g = lambda: logging.exception(e)

    class C:
        logging.exception(e)

    def g(x=logging.exception(e)):
        try:
            pass
        except B as inner:
            logging.exception(inner)

    [logging.exception(e) for _ in "a"]

try:
    pass
except A as deleted:
    del deleted
    logging.exception(deleted)

try:
    pass
except A as rebound:
    assert (rebound := rebound)
    logging.exception("m %s", rebound)
