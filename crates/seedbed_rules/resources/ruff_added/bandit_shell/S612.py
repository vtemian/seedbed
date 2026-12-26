import logging.config
from logging import config
from logging.config import listen

logging.config.listen(9999)
config.listen()
listen(port=1)
listen(verify=None)
listen(**value)
