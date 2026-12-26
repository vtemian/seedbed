import os
from os import getenv

os.getenv("A")
os.getenv(1)
os.getenv(key=b"A")
os.getenv("A" if x else 1)
os.getenv("A" + "B")
os.getenv(1 + "a")
os.getenv(x)
os.getenv(*(1,))
os.getenv()
getenv(None)
os.environ.get(1)
value: "os.getenv(1)" = 1
