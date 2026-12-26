import logging
import logging as log_module
from logging import error, exception, getLogger
from flask import current_app
from . import logger as relative_logger
from other import logger as other_logger
import builtins

logger = logging.getLogger(__name__)
my_log = object()
silent = object()


class catalog:
    pass


try:
    pass
except (ValueError, (KeyError, builtins.Exception), BaseException):
    pass
except Exception as e:
    logger.exception("x")
except Exception:
    logger.error("x", exc_info=True)
except Exception:
    logger.error("x", exc_info=False)
except Exception:
    logger.error("x", exc_info=())
except Exception:
    logger.error("x", exc_info=list())
except Exception:
    logger.error("x", exc_info=tuple([]))
except Exception:
    logger.error("x", exc_info=f"")
except Exception:
    logger.error("x", exc_info=0.0)
except Exception:
    logger.error("x", exc_info=b"")
except Exception:
    logger.error("x", exc_info=some)
except Exception:
    my_log.critical("x", exc_info=1)
except Exception:
    silent.critical("x", exc_info=1)
except Exception:
    catalog.exception("x")
except Exception:
    self.log.exception("x")
except Exception:
    a.b.MY_LOGGER.exception("x")
except Exception:
    relative_logger.exception("x")
except Exception:
    other_logger.exception("x")
except Exception:
    current_app.logger.exception("x")
except Exception:
    getLogger().exception("x")
except Exception:
    make_logger().exception("x")
except Exception:
    logging.Logger("x").warning("x", exc_info=True)
except Exception:
    exception("x")
except Exception:
    error("x", exc_info=True)
except Exception:
    log_module.warn("x", exc_info=True)
except Exception:
    logger.fatal("x", exc_info=True)
except Exception:
    if x:
        raise
except Exception:
    with x:
        for a in b:
            while c:
                raise
except Exception:
    match x:
        case 1:
            raise
except Exception:
    try:
        raise
    finally:
        pass
except Exception:
    def f():
        raise
except Exception as e:
    raise ValueError from e
except Exception as e:
    raise e
except Exception as e:
    raise ValueError(e)
except:
    pass
