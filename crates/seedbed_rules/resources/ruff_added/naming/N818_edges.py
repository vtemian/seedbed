class Bad(ValueError):
    pass


class Other(Exception, metaclass=Meta):
    pass


class Attribute(module.CustomError):
    pass


class Keyword(base=Exception):
    pass


class Base(BaseException):
    pass


class FineError(Exception):
    pass


class setUp(Exception):
    pass
