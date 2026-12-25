import ssl

ssl._create_unverified_context()
context = ssl._create_unverified_context(protocol)
ssl.create_default_context()
ssl.SSLContext(protocol)
