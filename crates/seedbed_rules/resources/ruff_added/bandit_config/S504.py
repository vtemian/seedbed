import ssl
from OpenSSL import SSL

ssl.wrap_socket()
ssl.wrap_socket(ssl_version=ssl.PROTOCOL_SSLv3)
ssl.wrap_socket(ssl_version=PROTOCOL_TLSv1)
ssl.wrap_socket(ssl_version=a.b.PROTOCOL_TLSv1_1)
ssl.wrap_socket(ssl_version=ssl.PROTOCOL_TLS)
ssl.wrap_socket(ssl_version="PROTOCOL_TLSv1")
ssl.wrap_socket(**kwargs)
SSL.Context(method=SSL.TLSv1_METHOD)
SSL.Context(SSL.TLSv1_METHOD)
ssl.SSLContext(protocol=ssl.PROTOCOL_SSLv2)
