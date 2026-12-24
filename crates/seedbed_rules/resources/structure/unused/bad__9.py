class Row:
    width: int
    model_config = {}


def area(row: Row):
    return row["width"]


print(area)
