from cryptography.hazmat.primitives.asymmetric import dsa, ec, rsa
from cryptography.hazmat.primitives import asymmetric
from Crypto.PublicKey import RSA
from Cryptodome.PublicKey import DSA

dsa.generate_private_key(1024)
dsa.generate_private_key(key_size=2047)
dsa.generate_private_key(key_size=2048)
dsa.generate_private_key(key_size=-1)
dsa.generate_private_key(key_size=0x3FF)
dsa.generate_private_key(key_size=65536)
dsa.generate_private_key(key_size=1024.0)
dsa.generate_private_key(*a, 1024)
rsa.generate_private_key(65537, 1024)
rsa.generate_private_key(1024, 65537)
rsa.generate_private_key(65537)
ec.generate_private_key(ec.SECP192R1)
ec.generate_private_key(curve=ec.SECT163K1)
ec.generate_private_key(ec.SECP192R1())
ec.generate_private_key(asymmetric.ec.SECT163R2)
ec.generate_private_key(other.SECP192R1)
ec.generate_private_key(ec.SECP384R1)
RSA.generate(1024)
RSA.generate(bits=4096)
DSA.generate(bits=1024)
x: "RSA.generate(512)"
