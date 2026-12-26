from a import WindowsError

WindowsError = 1


def WindowsError():
    pass


def f(WindowsError):
    WindowsError = 2


g = lambda WindowsError: 1


class WindowsError:
    WindowsError = 1
    x = WindowsError

    def WindowsError(self):
        pass
