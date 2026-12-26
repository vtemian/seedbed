import os
import stat
from os import chmod
from stat import S_IWOTH

os.chmod("f", 0o777 ^ 0o777)
os.chmod("f", (x ^ x) | 0o2)
os.chmod("f", (x ^ x) ^ 0o10)
os.chmod("f", x ^ y)
os.chmod("f", stat.S_IWOTH ^ stat.S_IWOTH)
os.chmod("f", S_IWOTH)
os.chmod("f", x | 0o2)
os.chmod("f", x & 0o2)
os.chmod("f", 0o2 & 0o7)
os.chmod("f", 0o2 + 0o10)
os.chmod("f", -1)
os.chmod("f", 0o10000)
os.chmod("f", 123456789012345678901234567890)
os.chmod("f", 123456789012345678901234567890 & 0o2)
os.chmod("f", mode=0o2)
os.chmod("f", *a, 0o2)
os.chmod(*a, 0o2)
os.chmod("f")
chmod("f", 0o12)
chmod("f", True)
chmod("f", 2.0)
chmod("f", stat.S_IRWXU | stat.S_IRGRP)
chmod("f", stat.S_IRWXO)
chmod("f", stat.other)


x: "os.chmod('f', 0o777)"
