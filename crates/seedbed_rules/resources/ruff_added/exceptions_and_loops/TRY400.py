import logging
import sys
from logging import error

logger = logging.getLogger(__name__)


def calls(self):
    try:
        run()
    except E:
        logger.error("x")
        self.log.error("x")
        unrelated.error("x")
        error("x")
        logging.getLogger().error("x")
        logger.error("x", exc_info=True)
        logger.error("x", exc_info=sys.exc_info())
        logger.error("x", exc_info=False)

        def inner():
            logger.error("x")

        try:
            logger.error("x")
        except F:
            logger.error("x")
