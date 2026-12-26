from socket import timeout


def later():
    raise IOError
    IOError = 1


def caught(a):
    try:
        a()
    except (IOError, timeout):
        pass
    IOError = 1
    timeout = 1


del EnvironmentError
raise EnvironmentError
