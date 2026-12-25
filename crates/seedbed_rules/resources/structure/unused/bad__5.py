from sqlalchemy import cast


class Column:
    pass


class Limit:
    pass


def TypeVar(name, bound):
    return name, bound


print(cast("Column", 1), TypeVar("T", bound="Limit"))
