class FTP:
    def clone(self):
        return FTP()


def connect():
    return open_session()


def open_session():
    return FTP.clone(FTP())
