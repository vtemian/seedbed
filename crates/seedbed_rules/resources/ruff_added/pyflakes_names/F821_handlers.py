value = 1


def restored():
    try:
        pass
    except ValueError as value:
        pass
    return value


def missing():
    try:
        pass
    except ValueError as absent:
        pass
    return absent


try:
    pass
except KeyError as max:
    pass
max(1, 2)


class Holder:
    try:
        pass
    except KeyError as value:
        pass
    found = value


def own_type():
    try:
        pass
    except own as own:
        pass


def deleted(local):
    del local
    try:
        pass
    except KeyError as local:
        pass
    return local


def lambda_type():
    try:
        pass
    except call(lambda: error) as error:
        pass
