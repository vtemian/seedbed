from .m import logger

try:
    pass
except E:
    logger.error("x")

from .m import log as renamed
from ..logs import logging

try:
    pass
except E:
    renamed.error("x")
    logging.error("x")
    logging.exception(E)
