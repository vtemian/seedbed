import logging
import pickle
import re
import subprocess
import tempfile
from collections import namedtuple


def later_local(a):
    subprocess.run(a)
    pickle.loads(a)
    logging.getLogger(__name__).warn(a)
    re.sub("a", "b", a, re.IGNORECASE)
    tempfile.mktemp()
    subprocess = 1
    pickle = 1
    logging = 1
    re = 1
    tempfile = 1


def handler(a):
    try:
        import json
    except ImportError:
        json = None
    else:
        json.loads(a)
    subprocess.run(a)


subprocess.run([])
del subprocess


def after_deletion(a):
    subprocess.run(a)
