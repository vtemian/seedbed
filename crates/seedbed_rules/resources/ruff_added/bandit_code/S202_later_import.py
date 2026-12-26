def a(t):
    t.extractall()


def b():
    import tarfile
    return tarfile


def c(t):
    t.extractall()
    return lambda: t.extractall()
