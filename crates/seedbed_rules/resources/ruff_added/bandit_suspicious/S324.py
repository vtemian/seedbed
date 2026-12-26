import crypt
import hashlib
from hashlib import md5 as digest

hashlib.new("MD5")
hashlib.new("Sha1", usedforsecurity=True)
hashlib.new("sha256")
hashlib.new(name="md4")
hashlib.new(b"md5")
hashlib.new(value)
hashlib.new("md5", usedforsecurity=False)
hashlib.new("md5", usedforsecurity=0)
hashlib.md5()
hashlib.sha(value, usedforsecurity=None)
digest(usedforsecurity=False)
digest()
hashlib.sha256()
crypt.crypt("a", crypt.METHOD_MD5)
crypt.crypt("a", salt=crypt.METHOD_CRYPT)
crypt.crypt("a", "ab")
crypt.crypt("a")
crypt.mksalt(crypt.METHOD_BLOWFISH)
crypt.mksalt(method=crypt.METHOD_SHA256)
crypt.mksalt()
x: hashlib.md5() = 1
