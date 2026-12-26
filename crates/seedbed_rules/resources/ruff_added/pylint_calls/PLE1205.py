import logging
import logging as log_module
from logging import error, info as inform
from flask import current_app
from other import logger as foreign

logger = logging.getLogger(__name__)
LOG = 1
blog = object()


class Logger:
    pass


def make_log():
    pass


logging.info("%s", 1, 2)
logging.info("%s %s", 1)
logging.info("%s %s")
logging.info("%s %s", 1, extra={})
logging.info("x", 1)
logging.log(1, "%s", 1, 2)
log_module.warning("%s", 1, 2)
logger.warn("%s", 1, 2)
logger.exception("%s %s", 1)
LOG.debug("", 1)
blog.debug("", 1)
foreign.critical("", 1)
current_app.logger.error("", 1)
self.log.info("", 1)
self.LOGGING.info("", 1)
self.thing.info("", 1)
Logger.info("", 1)
make_log.info("", 1)
print.info("", 1)
logging.getLogger().info("", 1)
logging.Logger("a").info("", 1)
other().info("", 1)
catalog[0].info("", 1)
"".info("", 1)
undefined_logger.info("", 1)
error("", 1)
inform("%s")
inform("%s %s", 1)
logging.info("%s", *args, 2)
logging.info("%s", 1, 2, **kwargs)
logging.info("%(a)s", 1, 2)
logging.info("%*s", 1, 2, 3)
logging.info("%", 1)
logging.info(f"", 1)
logging.info(msg="%s")
logging.trace("", 1)
